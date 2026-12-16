import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k a b : ℕ),
    G.chromaticNumber = (k : ENat) →
    G.CliqueFree k →
    1 < a →
    1 < b →
    a + b = k + 1 →
    ∃ S : Set V,
      (a : ENat) ≤ (G.induce S).chromaticNumber ∧
      (b : ENat) ≤ (G.induce Sᶜ).chromaticNumber
