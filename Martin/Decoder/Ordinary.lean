module

public import Martin.Decoder.Approximation

/-!
# Compiling every depth of the decoder into ordinary program syntax

An ordinary program takes a pair of ordinary oracle-program codes as input.
One fixed syntactic step adds a fair 33-of-64 majority layer. Iterating that
step is primitive recursive, so the requested depth is a genuine input to one
partial recursive computation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Martin.Decoder

open _root_.Martin.Computability
open Encodable Computable

abbrev Code := Nat.Partrec.Code

/-- Reject numerical answers other than zero and one at a bounded stage. -/
def readBitOption (p : Option ℕ) : Option Bool :=
  if p = some 0 then some false else if p = some 1 then some true else none

theorem primrec_readBitOption : Primrec readBitOption :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (some 0)))
    (Primrec.const (some false))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (some 1)))
      (Primrec.const (some true)) (Primrec.const none))

theorem readBitOption_coe (p : Option ℕ) :
    (readBitOption p : Part Bool) = readBit (p : Part ℕ) := by
  cases p with
  | none => simp [readBitOption, readBit]
  | some n =>
      by_cases h0 : n = 0
      · subst n; simp [readBitOption, readBit]
      · by_cases h1 : n = 1
        · subst n; simp [readBitOption, readBit]
        · simp [readBitOption, readBit, h0, h1]

@[simp] theorem readBit_map_bit (p : Part Bool) : readBit (p.map bit) = p := by
  apply Part.ext
  intro b
  rw [mem_readBit_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨c, hc, he⟩
    have hcb : c = b := by cases c <;> cases b <;> simp_all [bit]
    simpa only [hcb] using hc
  · intro hb
    exact ⟨b, hb, rfl⟩

theorem partrec_readBit {α : Type*} [Primcodable α] {p : α → Part ℕ}
    (hp : Partrec p) : Partrec (fun a => readBit (p a)) := by
  apply hp.bind
  have h : Partrec (fun a : α × ℕ => (readBitOption (some a.2) : Part Bool)) := Computable.ofOption
    (primrec_readBitOption.comp (Primrec.option_some.comp Primrec.snd)).to_comp
  apply h.of_eq
  intro a
  simpa only [readBit, Part.coe_some, Part.bind_some] using readBitOption_coe (some a.2)

/-- Compile the fixed oracle program with an ordinary program as its oracle. -/
theorem exists_child_template (Q : OracleCode) :
    ∃ c : Code, ∀ (e : Code) (s n : ℕ),
      c.eval (encode ((e, s), n)) = OracleCode.eval e.eval Q (Nat.pair s n) := by
  have he := OracleCode.eval_partrec Nat.Partrec.Code.eval_part Q
  have h : Partrec (fun p : (Code × ℕ) × ℕ =>
      OracleCode.eval p.1.1.eval Q (Nat.pair p.1.2 p.2)) :=
    he.comp (fst.comp fst)
      (Primrec₂.natPair.to_comp.comp (snd.comp fst) snd)
  obtain ⟨c, hc⟩ := partrec_code h
  exact ⟨c, fun e s n => hc ((e, s), n)⟩

/-- A parameterized child program, with the source code and child index fixed. -/
def childCode (template : Code) (e : Code) (s : ℕ) : Code :=
  template.curry (encode (e, s))

theorem primrec_childCode (template : Code) : Primrec₂ (childCode template) :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const template) Primrec.encode

theorem childCode_eval {Q : OracleCode} {template : Code}
    (htemplate : ∀ (e : Code) (s n : ℕ),
      template.eval (encode ((e, s), n)) = OracleCode.eval e.eval Q (Nat.pair s n))
    (e : Code) (s : Fin 64) : (childCode template e s.val).eval = child Q e.eval s := by
  funext n
  simpa only [childCode, Nat.Partrec.Code.eval_curry, child,
    encode_prod_val, encode_nat] using htemplate e s.val n

/-- One fair bounded vote from a lower-level ordinary decoder program. -/
def stageVote (template : Code) (p : Code × (Code × Code)) (t : ℕ)
    (s : Fin 64) : Option Bool :=
  readBitOption (p.1.evaln t (encode
    (childCode template p.2.1 s.val, childCode template p.2.2 s.val)))

/-- The bounded majority test at one stage. -/
def majorityStage (template : Code) (p : Code × (Code × Code)) (t : ℕ) : Option Bool :=
  majorityOption (stageVote template p t)

theorem primrec_stageVote (template : Code) :
    Primrec (fun p : (Code × (Code × Code)) × ℕ => stageVote template p.1 p.2) := by
  apply Primrec.fin_curry.mpr
  have params : Primrec (fun p : ((Code × (Code × Code)) × ℕ) × Fin 64 => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have oracles : Primrec (fun p : ((Code × (Code × Code)) × ℕ) × Fin 64 => p.1.1.2) :=
    Primrec.snd.comp params
  have he₁ := (primrec_childCode template).comp
    (Primrec.fst.comp oracles) (Primrec.fin_val.comp Primrec.snd)
  have he₂ := (primrec_childCode template).comp
    (Primrec.snd.comp oracles) (Primrec.fin_val.comp Primrec.snd)
  exact primrec_readBitOption.comp (Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp params)).pair
      (Primrec.encode.comp (he₁.pair he₂))))

theorem primrec_majorityStage (template : Code) : Primrec₂ (majorityStage template) :=
  (Primrec.dom_finite majorityOption).comp (primrec_stageVote template)

/-- Search fairly over the bounded stages for a majority. -/
def step (template : Code) (p : Code × (Code × Code)) : Part ℕ :=
  (Nat.rfindOpt (majorityStage template p)).map bit

theorem partrec_step (template : Code) : Partrec (step template) :=
  (Partrec.rfindOpt (primrec_majorityStage template).to_comp).map
    (bit_primrec.to_comp.comp snd)

theorem evaln_approximates (c : Code) (n : ℕ) :
    Approximates (c.eval n) (fun t => (c.evaln t n : Part ℕ)) := by
  constructor
  · intro t a ha
    exact Nat.Partrec.Code.evaln_sound (Part.mem_coe.mp ha)
  · intro a ha
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp ha
    exact ⟨t, fun k hk => Part.mem_coe.mpr (Nat.Partrec.Code.evaln_mono hk ht)⟩

theorem rfindOpt_eq_of_approximates {α : Type*} {p : Part α} {f : ℕ → Option α}
    (h : Approximates p (fun t => (f t : Part α))) : Nat.rfindOpt f = p := by
  apply Part.ext
  intro a
  constructor
  · intro ha
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec ha
    exact h.1 t a (Part.mem_coe.mpr ht)
  · intro ha
    obtain ⟨t, ht⟩ := h.2 a ha
    have hd : (Nat.rfindOpt f).Dom :=
      Nat.rfindOpt_dom.mpr ⟨t, a, Part.mem_coe.mp (ht t le_rfl)⟩
    have hv := Part.get_mem hd
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hv
    have heq := Part.mem_unique (h.1 k _ (Part.mem_coe.mpr hk)) ha
    simpa only [heq] using hv

theorem step_eq (template : Code) (p : Code × (Code × Code)) :
    step template p = (majority (fun s : Fin 64 => readBit
      (p.1.eval (encode
        (childCode template p.2.1 s.val, childCode template p.2.2 s.val))))).map bit := by
  unfold step
  congr 1
  apply rfindOpt_eq_of_approximates
  apply majorityOption_approximates
  intro s
  simpa only [stageVote, readBitOption_coe] using
    readBit_approximates (evaln_approximates p.1
      (encode (childCode template p.2.1 s.val, childCode template p.2.2 s.val)))

/-- The depth-zero ordinary program reads and XORs the two source first bits. -/
def base (p : Code × Code) : Part ℕ :=
  ((readBit (p.1.eval 0)).bind fun a =>
    (readBit (p.2.eval 0)).map (Bool.xor a)).map bit

theorem partrec_base : Partrec base := by
  unfold base
  have hu : Partrec (fun p : Code × Code => readBit (p.1.eval 0)) :=
    partrec_readBit (Nat.Partrec.Code.eval_part.comp fst (const 0))
  have hv : Partrec (fun p : (Code × Code) × Bool => readBit (p.1.2.eval 0)) :=
    partrec_readBit (Nat.Partrec.Code.eval_part.comp (snd.comp fst) (const 0))
  have hxor : Computable (fun p : ((Code × Code) × Bool) × Bool =>
      Bool.xor p.1.2 p.2) :=
    ((Primrec.dom_bool₂ Bool.xor).comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
  have hinner : Partrec₂ (fun p : Code × Code => fun a : Bool =>
      (readBit (p.2.eval 0)).map (Bool.xor a)) := hv.map hxor
  have houter : Partrec (fun p : Code × Code =>
      (readBit (p.1.eval 0)).bind fun a =>
        (readBit (p.2.eval 0)).map (Bool.xor a)) := hu.bind hinner
  exact houter.map (bit_primrec.to_comp.comp snd)

/-- Iteration happens on ordinary program syntax; depth remains an input. -/
def levelCode (baseProgram stepProgram : Code) : ℕ → Code :=
  Nat.rec baseProgram (fun _ c => stepProgram.curry (encode c))

theorem primrec_levelCode (baseProgram stepProgram : Code) :
    Primrec (levelCode baseProgram stepProgram) :=
  Primrec.nat_rec₁ baseProgram (Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const stepProgram) (Primrec.encode.comp Primrec.snd))

/-- One ordinary program accepts both source programs and an arbitrary depth.
It fairly evaluates only enough branches to find a strict majority. -/
theorem exists_ordinary_decoder (Q : OracleCode) :
    ∃ c : Code, ∀ (u v : Code) (n : ℕ),
      c.eval (encode ((u, v), n)) = (decode Q u.eval v.eval n).map bit := by
  obtain ⟨template, htemplate⟩ := exists_child_template Q
  obtain ⟨baseProgram, hbase⟩ := partrec_code partrec_base
  obtain ⟨stepProgram, hstep⟩ := partrec_code (partrec_step template)
  have hlevel : ∀ n (u v : Code),
      (levelCode baseProgram stepProgram n).eval (encode (u, v)) =
        (decode Q u.eval v.eval n).map bit := by
    intro n
    induction n with
    | zero =>
        intro u v
        exact hbase (u, v)
    | succ n ih =>
        intro u v
        change (stepProgram.curry (encode (levelCode baseProgram stepProgram n))).eval
          (encode (u, v)) = _
        rw [Nat.Partrec.Code.eval_curry]
        change stepProgram.eval (encode (levelCode baseProgram stepProgram n, (u, v))) = _
        rw [hstep, step_eq]
        congr 1
        apply congrArg majority
        funext s
        rw [ih, readBit_map_bit, childCode_eval htemplate, childCode_eval htemplate]
  have heval : Partrec (fun p : (Code × Code) × ℕ =>
      (levelCode baseProgram stepProgram p.2).eval (encode p.1)) :=
    Nat.Partrec.Code.eval_part.comp
      ((primrec_levelCode baseProgram stepProgram).to_comp.comp snd)
      (Primrec.encode.to_comp.comp fst)
  obtain ⟨c, hc⟩ := partrec_code heval
  exact ⟨c, fun u v n => (hc ((u, v), n)).trans (hlevel n u v)⟩

end Martin.Decoder
