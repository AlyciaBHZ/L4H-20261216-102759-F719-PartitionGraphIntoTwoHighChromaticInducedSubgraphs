import TihanyRecolor

namespace Tihany
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b k : ℕ} {s : Finset V}

theorem representatives (hk : G.chromaticNumber = (k : ENat)) (sum : a + b = k + 1)
    (hs : G.IsNClique a s)
    (B : (G.induce (s : Set V)ᶜ).Coloring (Fin (b-1))) :
    ∃ f : Fin (b-1) → ↥((s : Set V)ᶜ : Set V),
      (∀ i, B (f i) = i) ∧ ∀ i, ∀ x ∈ s, G.Adj (f i) x := by
  classical
  let e := Finset.equivFinOfCardEq hs.card_eq
  let A : (G.induce (s : Set V)).Coloring (Fin a) :=
    Coloring.mk e (fun h eq => h.ne (e.injective eq))
  choose f hf hit using seesAll hk sum A B
  refine ⟨f, hf, ?_⟩
  intro i x hx
  obtain ⟨z, he, had⟩ := hit i (e ⟨x,hx⟩)
  have eq : z = ⟨x,hx⟩ := e.injective he
  rw [eq] at had
  exact had.symm

theorem nonedge (hk : G.chromaticNumber = (k : ENat)) (free : G.CliqueFree k)
    (hb : 1 < b) (sum : a + b = k + 1) (hs : G.IsNClique a s)
    (B : (G.induce (s : Set V)ᶜ).Coloring (Fin (b-1))) :
    ∃ x y : ↥((s : Set V)ᶜ : Set V), B x ≠ B y ∧ ¬G.Adj x y ∧
      ∀ z ∈ s, G.Adj x z ∧ G.Adj y z := by
  classical
  obtain ⟨f, hf, hit⟩ := representatives hk sum hs B
  by_contra! no
  let g : Fin (b-1) → V := fun i => (f i).val
  have neq {i j} (h : i ≠ j) : B (f i) ≠ B (f j) := by rwa [hf, hf]
  have pair : Pairwise (fun i j => G.Adj (g i) (g j)) := by
    intro i j hij
    by_contra hn
    obtain ⟨z, hz, contra⟩ := no (f i) (f j) (neq hij) hn
    exact contra (hit i z hz) (hit j z hz)
  have inj : Function.Injective g := fun i j e =>
    Classical.byContradiction fun h => (pair h).ne e
  let t := Finset.univ.image g
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (f i).property hx
  apply free (s ∪ t)
  constructor
  · intro x hx y hy nxy
    change x ∈ s ∪ t at hx
    change y ∈ s ∪ t at hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hs.isClique hx hy nxy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hit i x hx).symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hit i y hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact pair (show i ≠ j from fun eq => nxy (congrArg g eq))
  · rw [Finset.card_union_of_disjoint dis, hs.card_eq, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_fin]
    omega

end Tihany
