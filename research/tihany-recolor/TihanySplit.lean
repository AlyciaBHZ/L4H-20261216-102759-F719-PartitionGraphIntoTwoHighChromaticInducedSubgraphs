import TihanyClique

namespace Tihany
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b k : ℕ} {s : Finset V}

theorem cliqueBound (hs : G.IsNClique a s) :
    (a : ENat) ≤ (G.induce (s : Set V)).chromaticNumber := by
  classical
  refine le_chromaticNumber_of_pairwise_adj (ι := ↥s) (by simp [hs.card_eq])
    (fun x => x) ?_
  intro x y h
  exact hs.isClique x.property y.property (fun e => h (Subtype.ext e))

theorem localSplit (hk : G.chromaticNumber = (k : ENat)) (free : G.CliqueFree k)
    (hb : 1 < b) (sum : a + b = k + 1) (hs : G.IsNClique a s)
    (common : ∀ x y : V, x ≠ y → (∀ z ∈ s, G.Adj x z ∧ G.Adj y z) → G.Adj x y) :
    Split G a b := by
  by_contra bad
  obtain ⟨B⟩ := outside bad (cliqueBound hs)
  obtain ⟨x, y, diff, hn, hit⟩ := nonedge hk free hb sum hs B
  exact hn (common x y (fun eq => diff (congrArg B (Subtype.ext eq))) hit)

theorem fewCommon (hk : G.chromaticNumber = (k : ENat))
    (sum : a + b = k + 1) (hs : G.IsNClique a s) [Fintype V]
    (few : Nat.card {v : V // ∀ z ∈ s, G.Adj v z} < b-1) :
    Split G a b := by
  classical
  by_contra bad
  obtain ⟨B⟩ := outside bad (cliqueBound hs)
  obtain ⟨f, hf, hit⟩ := representatives hk sum hs B
  let g : Fin (b-1) → {v : V // ∀ z ∈ s, G.Adj v z} :=
    fun i => ⟨f i, hit i⟩
  have inj : Function.Injective g := by
    intro i j eq
    have e : f i = f j := Subtype.ext (congrArg (fun x : {v : V // ∀ z ∈ s, G.Adj v z} => x.val) eq)
    exact (hf i).symm.trans ((congrArg B e).trans (hf j))
  have bound := Nat.card_le_card_of_injective g inj
  rw [Nat.card_fin] at bound
  exact (not_lt.mpr bound) few

def Residual : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k a b : ℕ),
    G.chromaticNumber = (k : ENat) → G.CliqueFree k →
    1 < a → 1 < b → a + b = k + 1 →
    (∀ s : Finset V, G.IsNClique a s →
      b-1 ≤ Nat.card {v : V // ∀ z ∈ s, G.Adj v z} ∧
      ∃ x y : V, x ≠ y ∧ ¬G.Adj x y ∧ ∀ z ∈ s, G.Adj x z ∧ G.Adj y z) →
    Split G a b

theorem reduction : wishpool_target_prop ↔ Residual := by
  constructor
  · intro h V _ G k a b hk free ha hb sum _
    exact h V G k a b hk free ha hb sum
  intro h V inst G k a b hk free ha hb sum
  change Split G a b
  by_contra bad
  apply bad
  apply h V G k a b hk free ha hb sum
  intro s hs
  refine ⟨le_of_not_gt (fun lt => bad (fewCommon hk sum hs lt)), ?_⟩
  obtain ⟨B⟩ := outside bad (cliqueBound hs)
  obtain ⟨x, y, diff, hn, hit⟩ := nonedge hk free hb sum hs B
  exact ⟨x, y, fun eq => diff (congrArg B (Subtype.ext eq)), hn, hit⟩

#print axioms seesAll
#print axioms localSplit
#print axioms reduction
end Tihany
