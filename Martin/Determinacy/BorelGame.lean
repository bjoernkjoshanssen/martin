module

public import Martin.Computability.Topology
public import Martin.Determinacy.EffectivePlay
public import Martin.Determinacy.BorelDet.Proof.borel_determinacy

/-!
# Binary strategies for Borel games

A winning strategy on the full binary tree extends to a total function on
finite bit strings. A play that follows this function on the winning player's
turns belongs to the strategy's subtree and therefore has the winning payoff.
-/

@[expose] public section

namespace Martin.Determinacy

open MeasureTheory GaleStewartGame
open _root_.Descriptive _root_.Descriptive.Tree Stream'.Discrete
open _root_.Martin.Computability

/-- The full binary game whose first player wins exactly on `s`. -/
def binaryGame (s : Set Oracle) : Game Bool where
  tree := ⊤
  payoff := {x | x.val ∈ s}

/-- The payoff in the full binary game has the original Cantor-space Borel
structure, restricted to the full tree's body. -/
theorem measurableSet_binaryGame_payoff {s : Set Oracle} (hs : MeasurableSet s) :
    MeasurableSet[borel _] (binaryGame s).payoff := by
  have hs' : MeasurableSet[borel Oracle] s := by
    rwa [← BorelSpace.measurable_eq]
  exact continuous_subtype_val.borel_measurable hs'

/-- A binary strategy is made total by returning false on the other player's
turns; these extra values are never used by a compatible play. -/
noncomputable def strategyFunction {p : Player} (S : Strategy (⊤ : tree Bool) p) :
    List Bool → Bool := by
  classical
  exact fun x => if h : IsPosition x p then (S ⟨x, CompleteSublattice.mem_top⟩ h).val else false

/-- Following a totalized strategy on its turns places a play in its subtree. -/
theorem mem_body_strategyFunction {p : Player} (S : Strategy (⊤ : tree Bool) p)
    (x : Oracle)
    (hfollow : ∀ n, n % 2 = p.toNat →
      x n = strategyFunction S (Stream'.take n x)) :
    x ∈ body S.pre.subtree := by
  intro u hu
  refine ⟨CompleteSublattice.mem_top, ?_⟩
  intro v a hprefix hturn
  have hxva := principalOpen_mono hprefix hu
  obtain ⟨hxv, hxa⟩ := principalOpen_concat.mp hxva
  have hv := (principalOpen_iff_restrict x v).mp hxv
  have hmove := hfollow v.length hturn
  apply Set.mem_singleton_iff.mpr
  apply Subtype.ext
  change a = (S ⟨v, _⟩ hturn).val
  calc
    a = x v.length := hxa.symm
    _ = strategyFunction S v := by simpa only [← hv] using hmove
    _ = _ := by simp [strategyFunction, hturn]

/-- Determinacy supplies a total bit strategy enforcing membership or
nonmembership for every play that follows it on the appropriate turns. -/
theorem binary_determined_follows (s : Set Oracle)
    (hdet : (binaryGame s).IsDetermined) :
    (∃ σ : List Bool → Bool, ∀ x : Oracle,
      (∀ n, n % 2 = bit false → x n = σ (Stream'.take n x)) → x ∈ s) ∨
    (∃ σ : List Bool → Bool, ∀ x : Oracle,
      (∀ n, n % 2 = bit true → x n = σ (Stream'.take n x)) → x ∉ s) := by
  obtain ⟨p, S, hS⟩ := hdet
  cases p with
  | zero =>
      refine Or.inl ⟨strategyFunction S, ?_⟩
      intro x hx
      have hbody := mem_body_strategyFunction S x hx
      obtain ⟨⟨y, _⟩, hy, hyx⟩ := hS hbody
      change y ∈ s at hy
      change y = x at hyx
      subst y
      exact hy
  | one =>
      refine Or.inr ⟨strategyFunction S, ?_⟩
      intro x hx
      have hbody := mem_body_strategyFunction S x hx
      obtain ⟨⟨y, _⟩, hy, hyx⟩ := hS hbody
      change y ∉ s at hy
      change y = x at hyx
      subst y
      exact hy

/-- The recursively constructed play follows the total winning strategy. -/
theorem binary_determined_play (s : Set Oracle)
    (hdet : (binaryGame s).IsDetermined) :
    (∃ σ : List Bool → Bool, ∀ z : Oracle, play σ false z ∈ s) ∨
    (∃ σ : List Bool → Bool, ∀ z : Oracle, play σ true z ∉ s) := by
  rcases binary_determined_follows s hdet with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact Or.inl ⟨σ, fun z => hσ _ (play_follows σ false z)⟩
  · exact Or.inr ⟨σ, fun z => hσ _ (play_follows σ true z)⟩

/-- Borel determinacy supplies a total binary strategy whose recursively
constructed plays all have the winning payoff. -/
theorem binary_borel_determined_play (s : Set Oracle) (hs : MeasurableSet s) :
    (∃ σ : List Bool → Bool, ∀ z : Oracle, play σ false z ∈ s) ∨
    (∃ σ : List Bool → Bool, ∀ z : Oracle, play σ true z ∉ s) := by
  apply binary_determined_play s
  exact GaleStewartGame.borel_determinacy (measurableSet_binaryGame_payoff hs)
    _root_.Descriptive.Tree.top_isPruned

end Martin.Determinacy
