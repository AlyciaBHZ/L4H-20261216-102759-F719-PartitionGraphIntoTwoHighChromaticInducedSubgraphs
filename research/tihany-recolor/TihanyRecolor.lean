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

namespace Tihany
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b k : ℕ} {S : Set V}

def Split (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ S : Set V, (a : ENat) ≤ (G.induce S).chromaticNumber ∧
    (b : ENat) ≤ (G.induce Sᶜ).chromaticNumber

theorem outside (bad : ¬ Split G a b) (ha : (a : ENat) ≤ (G.induce S).chromaticNumber) :
    (G.induce Sᶜ).Colorable (b - 1) := by
  have h : ¬ (b : ENat) ≤ (G.induce Sᶜ).chromaticNumber :=
    fun e => bad ⟨S, ha, e⟩
  rw [le_chromaticNumber_iff_colorable] at h
  push Not at h
  obtain ⟨n, hn, lt⟩ := h
  exact hn.mono (by omega)

theorem seesAll (hk : G.chromaticNumber = (k : ENat)) (sum : a + b = k + 1)
    (A : (G.induce S).Coloring (Fin a)) (B : (G.induce Sᶜ).Coloring (Fin (b-1)))
    (i : Fin (b-1)) :
    ∃ y : ↥(Sᶜ : Set V), B y = i ∧ ∀ j, ∃ x : S, A x = j ∧ G.Adj x y := by
  classical
  by_contra! h
  let T := {y : ↥(Sᶜ : Set V) // B y = i}
  have miss : ∀ y : T, ∃ j, ∀ x : S, A x = j → ¬G.Adj x y.val :=
    fun y => h y.val y.property
  choose fresh avoid using miss
  let R := {c : Fin (b-1) // c ≠ i}
  let f : ↥(Sᶜ : Set V) → Fin a ⊕ R := fun y =>
    if e : B y = i then .inl (fresh ⟨y,e⟩) else .inr ⟨B y,e⟩
  have cross (x : S) (y : ↥(Sᶜ : Set V)) (e : G.Adj x y) : Sum.inl (A x) ≠ f y := by
    unfold f
    split
    next he => exact fun eq => avoid ⟨y,he⟩ x (Sum.inl.inj eq) e
    next => simp
  have right (x y : ↥(Sᶜ : Set V)) (e : G.Adj x y) : f x ≠ f y := by
    have ne : B x ≠ B y := B.valid e
    unfold f
    split <;> split
    · exact (ne (by exact ‹B x = i›.trans ‹B y = i›.symm)).elim
    · simp
    · simp
    · exact fun eq => ne (congrArg Subtype.val (Sum.inr.inj eq))
  let C : G.Coloring (Fin a ⊕ R) := Coloring.mk
    (fun x => if e : x ∈ S then .inl (A ⟨x,e⟩) else f ⟨x,e⟩) (by
      intro x y e
      split <;> split
      · exact fun eq => A.valid (v := ⟨x,by assumption⟩) (w := ⟨y,by assumption⟩) e (Sum.inl.inj eq)
      · exact cross ⟨x,by assumption⟩ ⟨y,by assumption⟩ e
      · exact (cross ⟨y,by assumption⟩ ⟨x,by assumption⟩ e.symm).symm
      · exact right ⟨x,by assumption⟩ ⟨y,by assumption⟩ e)
  have bound := C.colorable.chromaticNumber_le
  rw [hk, Nat.cast_le, Fintype.card_sum, Fintype.card_fin] at bound
  have lt : Fintype.card R < b-1 := by
    have hlt : Fintype.card R < Fintype.card (Fin (b-1)) :=
      Fintype.card_subtype_lt (p := fun c => c ≠ i) (x := i) (by simp)
    simpa only [Fintype.card_fin] using hlt
  omega

end Tihany
