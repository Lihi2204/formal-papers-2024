module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-Particle Hard-Sphere State and Phase Space

Formalization of the three-particle configuration space $\mathbb{R}^{6d}$, unordered pair labels,
and hard-sphere phase space $\mathcal{D}_3$ from Section 2.1 of Théophile Dolmaire and Juan J.
L. Velázquez, *Collapse of
inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.Pair`, `Pair.fst`, `Pair.snd`, `Pair.other`, `Pair.ofNe`,
  `Pair.mapPerm`.
- `Papers.arxiv_2402_13803.ThreeBodyState`, `ThreeBodyState.toProd`,
  `ThreeBodyState.homeomorphProd`, `ThreeBodyState.continuous_pos`, `ThreeBodyState.continuous_vel`,
  `ThreeBodyState.continuous_mk`, `ThreeBodyState.continuousAt_mk`, `ThreeBodyState.perm`.
- `Papers.arxiv_2402_13803.phaseSpace`, `Papers.arxiv_2402_13803.phaseInterior`,
  `isOpen_phaseInterior`, `isClosed_phaseSpace`, `interior_phaseSpace_eq`,
  `phaseInterior_nonempty`, `perm_mem_phaseSpace_iff`, `perm_mem_phaseInterior_iff`.

## Source correspondence

Corresponds to `main.tex`, Section 2.1:
- Phase space $\mathcal{D}_3$ and its interior $\overset{\circ}{\mathcal{D}}_3$:
  `ThreeBodyState`, `phaseSpace`, `phaseInterior`,
  `isOpen_phaseInterior`, `isClosed_phaseSpace`, `interior_phaseSpace_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

/-! ### 1. Particle pairs -/

section Pair

/-- The three unordered pairs of distinct particles among `{0, 1, 2}`. -/
inductive Pair : Type
  | p01 | p02 | p12
  deriving DecidableEq, Repr

/-- Finite type instance for `Pair`. -/
instance instFintypePair : Fintype Pair where
  elems := {.p01, .p02, .p12}
  complete p := by cases p <;> simp

@[simp, grind =] theorem Pair.univ_eq : (Finset.univ : Finset Pair) = {.p01, .p02, .p12} := rfl
@[simp, grind =] theorem Pair.card : Fintype.card Pair = 3 := rfl

/-- Smaller particle index of a pair. -/
def Pair.fst : Pair → Fin 3 | .p01 => 0 | .p02 => 0 | .p12 => 1

/-- Larger particle index of a pair. -/
def Pair.snd : Pair → Fin 3 | .p01 => 1 | .p02 => 2 | .p12 => 2

/-- Spectator particle index outside a pair. -/
def Pair.other : Pair → Fin 3 | .p01 => 2 | .p02 => 1 | .p12 => 0

@[simp, grind =] theorem Pair.fst_p01 : Pair.fst .p01 = 0 := rfl
@[simp, grind =] theorem Pair.fst_p02 : Pair.fst .p02 = 0 := rfl
@[simp, grind =] theorem Pair.fst_p12 : Pair.fst .p12 = 1 := rfl
@[simp, grind =] theorem Pair.snd_p01 : Pair.snd .p01 = 1 := rfl
@[simp, grind =] theorem Pair.snd_p02 : Pair.snd .p02 = 2 := rfl
@[simp, grind =] theorem Pair.snd_p12 : Pair.snd .p12 = 2 := rfl
@[simp, grind =] theorem Pair.other_p01 : Pair.other .p01 = 2 := rfl
@[simp, grind =] theorem Pair.other_p02 : Pair.other .p02 = 1 := rfl
@[simp, grind =] theorem Pair.other_p12 : Pair.other .p12 = 0 := rfl

/-- The first endpoint of any `Pair` is strictly less than the second endpoint. -/
theorem Pair.fst_lt_snd (p : Pair) : p.fst < p.snd := by cases p <;> decide

/-- The two endpoints of any `Pair` are distinct. -/
theorem Pair.fst_ne_snd (p : Pair) : p.fst ≠ p.snd := p.fst_lt_snd.ne

/-- The spectator index of a `Pair` is distinct from its first endpoint. -/
theorem Pair.other_ne_fst (p : Pair) : p.other ≠ p.fst := by cases p <;> decide

/-- The spectator index of a `Pair` is distinct from its second endpoint. -/
theorem Pair.other_ne_snd (p : Pair) : p.other ≠ p.snd := by cases p <;> decide

/-- Exhaustive decomposition of `Fin 3` into `p.fst`, `p.snd`, and `p.other`. -/
theorem Pair.eq_or_eq_or_eq (p : Pair) (k : Fin 3) : k = p.fst ∨ k = p.snd ∨ k = p.other := by
  cases p <;> fin_cases k <;> simp

/-- Splits a sum over `Fin 3` into the endpoints and spectator of `p`. -/
theorem Pair.sum_fin_three (p : Pair) (f : Fin 3 → ℝ) :
    ∑ k : Fin 3, f k = f p.fst + f p.snd + f p.other := by
  rw [Fin.sum_univ_three]; cases p <;> simp <;> ring

/-- Canonical `Pair` corresponding to two distinct indices `i ≠ j` in `Fin 3`. -/
def Pair.ofNe {i j : Fin 3} (hij : i ≠ j) : Pair :=
  match i, j with
  | 0, 1 | 1, 0 => .p01 | 0, 2 | 2, 0 => .p02 | 1, 2 | 2, 1 => .p12
  | 0, 0 | 1, 1 | 2, 2 => absurd rfl hij

/-- Symmetry of `Pair.ofNe` under swapping distinct indices. -/
theorem Pair.ofNe_symm {i j : Fin 3} (hij : i ≠ j) : Pair.ofNe hij.symm = Pair.ofNe hij := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- The first endpoint of `Pair.ofNe hij` is `min i j`. -/
theorem Pair.fst_ofNe {i j : Fin 3} (hij : i ≠ j) : (Pair.ofNe hij).fst = min i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- The second endpoint of `Pair.ofNe hij` is `max i j`. -/
theorem Pair.snd_ofNe {i j : Fin 3} (hij : i ≠ j) : (Pair.ofNe hij).snd = max i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- The endpoints of `Pair.ofNe hij` are `{i, j}` in order or reversed order. -/
theorem Pair.fst_snd_ofNe {i j : Fin 3} (hij : i ≠ j) :
    ((Pair.ofNe hij).fst = i ∧ (Pair.ofNe hij).snd = j) ∨
      ((Pair.ofNe hij).fst = j ∧ (Pair.ofNe hij).snd = i) := by
  rw [Pair.fst_ofNe, Pair.snd_ofNe]
  rcases le_total i j with h | h
  · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩

@[simp, grind =] theorem Pair.ofNe_fst_snd (p : Pair) : Pair.ofNe p.fst_ne_snd = p := by
  cases p <;> rfl

/-- Two pairs with the same unordered set of endpoints are equal. -/
theorem Pair.eq_of_fst_snd {p q : Pair}
    (h : (p.fst = q.fst ∧ p.snd = q.snd) ∨ (p.fst = q.snd ∧ p.snd = q.fst)) : p = q := by
  cases p <;> cases q <;> simp_all

/-- Action of a permutation of `Fin 3` on `Pair`. -/
def Pair.mapPerm (σ : Equiv.Perm (Fin 3)) (p : Pair) : Pair :=
  Pair.ofNe (σ.injective.ne p.fst_ne_snd)

theorem Pair.mapPerm_def (σ : Equiv.Perm (Fin 3)) (p : Pair) :
    p.mapPerm σ = Pair.ofNe (σ.injective.ne p.fst_ne_snd) := rfl

@[simp, grind =] theorem Pair.mapPerm_refl (p : Pair) :
    p.mapPerm (Equiv.refl (Fin 3)) = p := by cases p <;> rfl

@[simp, grind =] theorem Pair.mapPerm_one (p : Pair) : p.mapPerm 1 = p := p.mapPerm_refl

/-- Endpoint pairs of `p.mapPerm σ` agree with `{σ p.fst, σ p.snd}`. -/
theorem Pair.fst_snd_mapPerm (σ : Equiv.Perm (Fin 3)) (p : Pair) :
    ((p.mapPerm σ).fst = σ p.fst ∧ (p.mapPerm σ).snd = σ p.snd) ∨
      ((p.mapPerm σ).fst = σ p.snd ∧ (p.mapPerm σ).snd = σ p.fst) :=
  Pair.fst_snd_ofNe (σ.injective.ne p.fst_ne_snd)

@[simp, grind =]
theorem Pair.mapPerm_comp (σ τ : Equiv.Perm (Fin 3)) (p : Pair) :
    p.mapPerm (σ * τ) = (p.mapPerm τ).mapPerm σ := by
  apply Pair.eq_of_fst_snd
  rcases p.fst_snd_mapPerm (σ * τ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases (p.mapPerm τ).fst_snd_mapPerm σ with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
    rcases p.fst_snd_mapPerm τ with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> simp_all [Equiv.Perm.mul_apply]

@[simp, grind =]
theorem Pair.other_mapPerm (σ : Equiv.Perm (Fin 3)) (p : Pair) :
    (p.mapPerm σ).other = σ p.other := by
  rcases (p.mapPerm σ).eq_or_eq_or_eq (σ p.other) with h | h | h
  · rcases p.fst_snd_mapPerm σ with ⟨k1, _⟩ | ⟨k1, _⟩
    · exact absurd (σ.injective (h.trans k1)) p.other_ne_fst
    · exact absurd (σ.injective (h.trans k1)) p.other_ne_snd
  · rcases p.fst_snd_mapPerm σ with ⟨_, k2⟩ | ⟨_, k2⟩
    · exact absurd (σ.injective (h.trans k2)) p.other_ne_snd
    · exact absurd (σ.injective (h.trans k2)) p.other_ne_fst
  · exact h.symm

@[simp, grind =] theorem Pair.mapPerm_inv_mapPerm (σ : Equiv.Perm (Fin 3)) (p : Pair) :
    (p.mapPerm σ).mapPerm σ⁻¹ = p := by
  rw [← Pair.mapPerm_comp, inv_mul_cancel, Pair.mapPerm_one]

@[simp, grind =] theorem Pair.mapPerm_mapPerm_inv (σ : Equiv.Perm (Fin 3)) (p : Pair) :
    (p.mapPerm σ⁻¹).mapPerm σ = p := by
  rw [← Pair.mapPerm_comp, mul_inv_cancel, Pair.mapPerm_one]

/-- `Pair.mapPerm σ` is injective on `Pair`. -/
theorem Pair.mapPerm_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (Pair.mapPerm σ) :=
  fun _ _ hpq ↦ by simpa using congrArg (Pair.mapPerm σ⁻¹) hpq

@[simp, grind =] theorem Pair.mapPerm_eq_iff (σ : Equiv.Perm (Fin 3)) (p q : Pair) :
    p.mapPerm σ = q.mapPerm σ ↔ p = q := (Pair.mapPerm_injective σ).eq_iff

end Pair

/-! ### 2. Three-body state space -/

section StateSpace

/-- Configuration of three hard spheres in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure ThreeBodyState (d : ℕ) : Type where
  /-- Positions of the three particles in `EuclideanSpace ℝ (Fin d)`. -/
  pos : Fin 3 → EuclideanSpace ℝ (Fin d)
  /-- Velocities of the three particles in `EuclideanSpace ℝ (Fin d)`. -/
  vel : Fin 3 → EuclideanSpace ℝ (Fin d)

namespace ThreeBodyState

variable {d : ℕ}

/-- Canonical equivalence between `ThreeBodyState d` and position/velocity pairs. -/
def toProd : ThreeBodyState d ≃
    (Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → EuclideanSpace ℝ (Fin d)) where
  toFun z := (z.pos, z.vel)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toProd_def (z : ThreeBodyState d) : z.toProd = (z.pos, z.vel) := rfl
@[simp, grind =] theorem toProd_apply (z : ThreeBodyState d) : z.toProd = (z.pos, z.vel) := rfl
@[simp, grind =] theorem toProd_symm_apply
    (p : (Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → EuclideanSpace ℝ (Fin d))) :
    (ThreeBodyState.toProd (d := d)).symm p = ⟨p.1, p.2⟩ := rfl

/-- Product topology on `ThreeBodyState d` induced by `ThreeBodyState.toProd`. -/
instance instTopologicalSpace (d : ℕ) : TopologicalSpace (ThreeBodyState d) :=
  TopologicalSpace.induced ThreeBodyState.toProd inferInstance

/-- Homeomorphism between `ThreeBodyState d` and position/velocity pairs. -/
def homeomorphProd : ThreeBodyState d ≃ₜ
    (Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → EuclideanSpace ℝ (Fin d)) where
  toEquiv := toProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] theorem homeomorphProd_apply (z : ThreeBodyState d) :
    z.homeomorphProd = (z.pos, z.vel) := rfl
@[simp, grind =] theorem homeomorphProd_symm_apply
    (p : (Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → EuclideanSpace ℝ (Fin d))) :
    (ThreeBodyState.homeomorphProd (d := d)).symm p = ⟨p.1, p.2⟩ := rfl

/-- Continuity of the position projection on `ThreeBodyState d`. -/
theorem continuous_pos :
    Continuous (ThreeBodyState.pos : ThreeBodyState d → Fin 3 → EuclideanSpace ℝ (Fin d)) :=
  continuous_fst.comp homeomorphProd.continuous

/-- Continuity of the velocity projection on `ThreeBodyState d`. -/
theorem continuous_vel :
    Continuous (ThreeBodyState.vel : ThreeBodyState d → Fin 3 → EuclideanSpace ℝ (Fin d)) :=
  continuous_snd.comp homeomorphProd.continuous

/-- Continuity criterion for maps into `ThreeBodyState d`. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {f g : X → Fin 3 → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : ThreeBodyState d)) :=
  continuous_induced_rng.mpr (hf.prodMk hg)

/-- `ContinuousAt` criterion for maps into `ThreeBodyState d`. -/
theorem continuousAt_mk {X : Type*} [TopologicalSpace X]
    {f g : X → Fin 3 → EuclideanSpace ℝ (Fin d)} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ (⟨f y, g y⟩ : ThreeBodyState d)) x :=
  homeomorphProd.isInducing.continuousAt_iff.mpr (hf.prodMk hg)

/-- Relabels the three particles by a permutation `σ : Equiv.Perm (Fin 3)`. -/
def perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) : ThreeBodyState d where
  pos i := z.pos (σ⁻¹ i)
  vel i := z.vel (σ⁻¹ i)

theorem perm_def (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) :
    z.perm σ = ⟨fun i ↦ z.pos (σ⁻¹ i), fun i ↦ z.vel (σ⁻¹ i)⟩ := rfl

@[simp, grind =] theorem perm_pos (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (i : Fin 3) :
    (z.perm σ).pos i = z.pos (σ⁻¹ i) := rfl
@[simp, grind =] theorem perm_vel (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (i : Fin 3) :
    (z.perm σ).vel i = z.vel (σ⁻¹ i) := rfl
@[simp, grind =] theorem perm_one (z : ThreeBodyState d) : z.perm 1 = z :=
  ThreeBodyState.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)
@[simp, grind =] theorem perm_mul (σ τ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) :
    z.perm (σ * τ) = (z.perm τ).perm σ :=
  ThreeBodyState.ext (funext fun i ↦ by simp [mul_inv_rev, Equiv.Perm.mul_apply])
    (funext fun i ↦ by simp [mul_inv_rev, Equiv.Perm.mul_apply])

/-- Continuity of the particle-relabeling action `ThreeBodyState.perm σ`. -/
theorem continuous_perm (σ : Equiv.Perm (Fin 3)) :
    Continuous (ThreeBodyState.perm σ : ThreeBodyState d → ThreeBodyState d) :=
  continuous_mk
    (continuous_pi fun i ↦ (continuous_apply (σ⁻¹ i)).comp continuous_pos)
    (continuous_pi fun i ↦ (continuous_apply (σ⁻¹ i)).comp continuous_vel)

end ThreeBodyState

end StateSpace

/-! ### 3. Phase space and interior -/

section PhaseSpace

private theorem forall_ne_iff_lt {d : ℕ} (P : ℝ → Prop) (x : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    (∀ i j : Fin 3, i ≠ j → P ‖x i - x j‖) ↔ ∀ i j : Fin 3, i < j → P ‖x i - x j‖ := by
  refine ⟨fun h i j hij ↦ h i j hij.ne, fun h i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · rw [norm_sub_rev]; exact h j i hgt

private theorem forall_ne_iff_pair {d : ℕ} (P : ℝ → Prop) (x : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    (∀ i j : Fin 3, i ≠ j → P ‖x i - x j‖) ↔ ∀ p : Pair, P ‖x p.snd - x p.fst‖ := by
  refine ⟨fun h p ↦ h p.snd p.fst p.fst_ne_snd.symm, fun h i j hij ↦ ?_⟩
  have hp := h (Pair.ofNe hij)
  rcases Pair.fst_snd_ofNe hij with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · rwa [hf, hs, norm_sub_rev] at hp
  · rwa [hf, hs] at hp

/-- Hard-sphere phase space $\mathcal{D}_3$ of non-overlapping configurations with diameter $1$.
-/
def phaseSpace (d : ℕ) : Set (ThreeBodyState d) :=
  {z | ∀ i j : Fin 3, i ≠ j → 1 ≤ ‖z.pos i - z.pos j‖}

theorem phaseSpace_def (d : ℕ) :
    phaseSpace d = {z | ∀ i j : Fin 3, i ≠ j → 1 ≤ ‖z.pos i - z.pos j‖} := rfl
theorem mem_phaseSpace_iff {d : ℕ} {z : ThreeBodyState d} :
    z ∈ phaseSpace d ↔ ∀ i j : Fin 3, i ≠ j → 1 ≤ ‖z.pos i - z.pos j‖ := Iff.rfl
theorem mem_phaseSpace_iff_lt {d : ℕ} {z : ThreeBodyState d} :
    z ∈ phaseSpace d ↔ ∀ i j : Fin 3, i < j → 1 ≤ ‖z.pos i - z.pos j‖ :=
  forall_ne_iff_lt (1 ≤ ·) z.pos
theorem mem_phaseSpace_iff_pair {d : ℕ} {z : ThreeBodyState d} :
    z ∈ phaseSpace d ↔ ∀ p : Pair, 1 ≤ ‖z.pos p.snd - z.pos p.fst‖ :=
  forall_ne_iff_pair (1 ≤ ·) z.pos

/-- Strictly non-overlapping configuration set $\overset{\circ}{\mathcal{D}}_3$. -/
def phaseInterior (d : ℕ) : Set (ThreeBodyState d) :=
  {z | ∀ i j : Fin 3, i ≠ j → 1 < ‖z.pos i - z.pos j‖}

theorem phaseInterior_def (d : ℕ) :
    phaseInterior d = {z | ∀ i j : Fin 3, i ≠ j → 1 < ‖z.pos i - z.pos j‖} := rfl
theorem mem_phaseInterior_iff {d : ℕ} {z : ThreeBodyState d} :
    z ∈ phaseInterior d ↔ ∀ i j : Fin 3, i ≠ j → 1 < ‖z.pos i - z.pos j‖ := Iff.rfl
theorem mem_phaseInterior_iff_lt {d : ℕ} {z : ThreeBodyState d} :
    z ∈ phaseInterior d ↔ ∀ i j : Fin 3, i < j → 1 < ‖z.pos i - z.pos j‖ :=
  forall_ne_iff_lt (1 < ·) z.pos
theorem mem_phaseInterior_iff_pair {d : ℕ} {z : ThreeBodyState d} :
    z ∈ phaseInterior d ↔ ∀ p : Pair, 1 < ‖z.pos p.snd - z.pos p.fst‖ :=
  forall_ne_iff_pair (1 < ·) z.pos

/-- Every state in `phaseInterior d` lies in `phaseSpace d`. -/
theorem phaseInterior_subset_phaseSpace {d : ℕ} : phaseInterior d ⊆ phaseSpace d :=
  fun _ hz i j hij ↦ (hz i j hij).le

/-- `phaseInterior d` is open in `ThreeBodyState d`. -/
theorem isOpen_phaseInterior {d : ℕ} : IsOpen (phaseInterior d) := by
  rw [show phaseInterior d = ⋂ p : Pair, {z | 1 < ‖z.pos p.snd - z.pos p.fst‖} by
    ext z; simp [mem_phaseInterior_iff_pair]]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const
    (((continuous_apply p.snd).comp ThreeBodyState.continuous_pos).sub
      ((continuous_apply p.fst).comp ThreeBodyState.continuous_pos)).norm

/-- `phaseSpace d` is closed in `ThreeBodyState d`. -/
theorem isClosed_phaseSpace {d : ℕ} : IsClosed (phaseSpace d) := by
  rw [show phaseSpace d = ⋂ p : Pair, {z | 1 ≤ ‖z.pos p.snd - z.pos p.fst‖} by
    ext z; simp [mem_phaseSpace_iff_pair]]
  exact isClosed_iInter fun p ↦ isClosed_le continuous_const
    (((continuous_apply p.snd).comp ThreeBodyState.continuous_pos).sub
      ((continuous_apply p.fst).comp ThreeBodyState.continuous_pos)).norm

/-- The topological interior of `phaseSpace d` equals `phaseInterior d`. -/
theorem interior_phaseSpace_eq {d : ℕ} : interior (phaseSpace d) = phaseInterior d := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal phaseInterior_subset_phaseSpace isOpen_phaseInterior)
  have hzMem : z ∈ phaseSpace d := interior_subset hz
  rw [mem_phaseInterior_iff]
  intro i j hij
  by_contra hlt
  have heq : ‖z.pos i - z.pos j‖ = 1 := le_antisymm (not_lt.mp hlt) (hzMem i j hij)
  let γ : ℝ → ThreeBodyState d := fun ε ↦
    ⟨fun k ↦ if k = j then z.pos j + ε • (z.pos i - z.pos j) else z.pos k, z.vel⟩
  have hγCont : Continuous γ := by
    refine ThreeBodyState.continuous_mk (continuous_pi fun k ↦ ?_) continuous_const
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]; exact continuous_const.add (continuous_id.smul continuous_const)
    · simp only [hkj, ↓reduceIte]; exact continuous_const
  have hγ0 : γ 0 = z := ThreeBodyState.ext
    (funext fun k ↦ by by_cases hkj : k = j <;> simp [γ, hkj]) rfl
  rcases Metric.mem_nhds_iff.mp
      (hγCont.continuousAt.preimage_mem_nhds (hγ0 ▸ mem_interior_iff_mem_nhds.mp hz)) with
    ⟨δ, hδ, hBall⟩
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hεPos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεLt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεBall : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hεPos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hdist : 1 ≤ ‖(γ ε).pos i - (γ ε).pos j‖ := hBall hεBall i j hij
  have hsub : (γ ε).pos i - (γ ε).pos j = (1 - ε) • (z.pos i - z.pos j) := by
    simp only [γ, hij, ↓reduceIte]; module
  rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), heq, mul_one] at hdist
  linarith

/-- Concrete witness showing `phaseInterior d` is nonempty for all `1 ≤ d`. -/
theorem phaseInterior_nonempty {d : ℕ} (hd : 1 ≤ d) : (phaseInterior d).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  refine ⟨⟨fun i ↦ (2 * (i : ℝ)) • e0, 0⟩, mem_phaseInterior_iff_lt.mpr fun i j hij ↦ ?_⟩
  have hsub : (2 * (i : ℝ)) • e0 - (2 * (j : ℝ)) • e0 = (2 * ((i : ℝ) - (j : ℝ))) • e0 := by
    module
  rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
  have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hij
  have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  linarith

/-- In dimension `d = 0`, `phaseSpace 0` is empty. -/
theorem phaseSpace_eq_empty_zero : phaseSpace 0 = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have h := hz 0 1 (by decide)
  rw [Subsingleton.elim (z.pos 0 - z.pos 1) 0, norm_zero] at h; linarith

/-- In dimension `d = 0`, `phaseInterior 0` is empty. -/
theorem phaseInterior_eq_empty_zero : phaseInterior 0 = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  exact absurd (phaseInterior_subset_phaseSpace hz) (by rw [phaseSpace_eq_empty_zero]; simp)

@[simp, grind =]
theorem perm_mem_phaseSpace_iff {d : ℕ} (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) :
    z.perm σ ∈ phaseSpace d ↔ z ∈ phaseSpace d := by
  simp only [mem_phaseSpace_iff, ThreeBodyState.perm_pos]
  exact ⟨fun h i j hij ↦ by simpa using h (σ i) (σ j) (σ.injective.ne hij),
    fun h i j hij ↦ h (σ⁻¹ i) (σ⁻¹ j) (σ⁻¹.injective.ne hij)⟩

@[simp, grind =]
theorem perm_mem_phaseInterior_iff {d : ℕ} (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) :
    z.perm σ ∈ phaseInterior d ↔ z ∈ phaseInterior d := by
  simp only [mem_phaseInterior_iff, ThreeBodyState.perm_pos]
  exact ⟨fun h i j hij ↦ by simpa using h (σ i) (σ j) (σ.injective.ne hij),
    fun h i j hij ↦ h (σ⁻¹ i) (σ⁻¹ j) (σ⁻¹.injective.ne hij)⟩

end PhaseSpace

end Papers.arxiv_2402_13803
