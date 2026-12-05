module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.Graph.Intertwining

/-!
# Graph Laplacians via Mapping Representations

Mapping representations `(Γ, c)` of finite weighted graph Laplacians, the associated weighted
mapping Hilbert space `MappingL2` (`ℓ²(X × Γ, w/2)`), the isometric intertwining embedding
`V : ℓ²(X × X, b/2) → ℓ²(X × Γ, w/2)`, and reformulations of `L` and `GE_Λ(K, ∞)` via directional
gradients. Intertwining curvature bounds on mapping representations live in
`Papers.arxiv_2401_05179.Graph.MappingRepBounds`.

## Main declarations

* `dirGrad`, `MappingRepresentation`, `MappingRepresentation.ofExistsUnique`,
  `MappingSupport`, `MappingL2`
* `MappingRepresentation.edgeToMap`, `MappingRepresentation.edgeToMapIsometry`,
  `MappingRepresentation.mapGrad`, `MappingRepresentation.dirGradOp`,
  `MappingRepresentation.mapMul`, `MappingRepresentation.mapInvolution`,
  `MappingRepresentation.mapVecCarreDuChamp`, `MappingRepresentation.mapVecCarreDuChampDiag`,
  `MappingRepresentation.mapVecCarreDuChamp₂`
* `MappingRepresentation.edgeToMap_isometry`, `MappingRepresentation.edgeToMap_grad`,
  `MappingRepresentation.edgeToMap_edgeMul_tensorFun`,
  `MappingRepresentation.edgeToMap_edgeInvolution`,
  `MappingRepresentation.vecCarreDuChamp_edgeToMap_adjoint`,
  `MappingRepresentation.laplacian_eq_sum_dirGradOp_adjoint_comp`,
  `MappingRepresentation.satisfiesGradEst_iff_dirGradOp`

## Source correspondence

* `Draft_2024_01_09_f.tex` (arXiv:2401.05179v1, Subsection
  `\label{subsec:mapping_rep}`, lines 647–733):
  - `\label{eq:dbc in mapping representation}`: `MappingRepresentation`
  - `\label{lem:tangent_space_mapping_rep}`: `MappingRepresentation.edgeToMap_isometry`,
    `MappingRepresentation.edgeToMap_grad`, `MappingRepresentation.edgeToMap_edgeMul_tensorFun`,
    `MappingRepresentation.edgeToMap_edgeInvolution`,
    `MappingRepresentation.vecCarreDuChamp_edgeToMap_adjoint`

## Formalization notes

* In `Draft_2024_01_09_f.tex`, line 684 (`arXiv:2401.05179v1`), the identity
  `b(x, y) = ∑_{δ(x) = y} c(x, δ) m(x)` is stated for all `x, y`; since `b(x, x) = 0` while
  `f(x) - f(δ x) = 0` when `δ(x) = x`, property (a) determines it for `x ≠ y`, which suffices
  unconditionally for the isometry of `V` and all parts of `lem:tangent_space_mapping_rep` on
  `MappingL2`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2401_05179

namespace WeightedGraphCurvature

/-! ### Directional gradients and mapping representations -/

/-- Directional difference operator `(∇_δ f)(x) = f(x) - f(δ(x))` along a map `δ : X → X`. -/
def dirGrad {X : Type*} (δ : X → X) (f : X → ℂ) (x : X) : ℂ := f x - f (δ x)
theorem dirGrad_def {X : Type*} (δ : X → X) (f : X → ℂ) (x : X) :
    dirGrad δ f x = f x - f (δ x) := rfl
@[simp, grind =] theorem dirGrad_apply {X : Type*} (δ : X → X) (f : X → ℂ) (x : X) :
    dirGrad δ f x = f x - f (δ x) := rfl
theorem dirGrad_id {X : Type*} (f : X → ℂ) (x : X) :
    dirGrad id f x = 0 := sub_self (f x)

/-- A mapping representation `(Γ, c)` of the graph Laplacian of a finite weighted graph `G`:
a finite set `maps` of self-maps `X → X` and nonnegative rates `c : X → maps → ℝ` decomposing `L`,
admitting unique local inverses where `c > 0`, and satisfying detailed balance. -/
structure MappingRepresentation {X : Type*} [Fintype X] (G : FiniteWeightedGraph X) where
  /-- Finite set `Γ` of maps from `X` to itself. -/ maps : Finset (X → X)
  /-- Nonnegative rate function `c(x, δ)` on `X × Γ`. -/ c : X → maps → ℝ
  /-- Local inverse map `δ ↦ δ⁻¹` on `Γ`. -/ inv : maps → maps
  /-- Nonnegativity `0 ≤ c(x, δ)`. -/ c_nonneg : ∀ (x : X) (δ : maps), 0 ≤ c x δ
  /-- Decomposition `L f(x) = ∑_{δ ∈ Γ} c(x, δ) ∇_δ f(x)` of the graph Laplacian. -/
  laplacian_eq : ∀ (f : VertexL2 G) (x : X),
    G.laplacian f x = ∑ δ : maps, (c x δ : ℂ) * dirGrad δ.1 f x
  /-- Local left-inverse property `δ⁻¹(δ(x)) = x` whenever `c(x, δ) > 0`. -/
  inv_apply : ∀ (δ : maps) (x : X), 0 < c x δ → (inv δ).1 (δ.1 x) = x
  /-- Uniqueness of `δ⁻¹ ∈ Γ` satisfying the local left-inverse property where `c(x, δ) > 0`. -/
  inv_unique : ∀ (δ γ : maps), (∀ x : X, 0 < c x δ → γ.1 (δ.1 x) = x) → γ = inv δ
  /-- Detailed balance `∑_{x, δ} F(x, δ) c(x, δ) m(x) = ∑_{x, δ} F(δ x, δ⁻¹) c(x, δ) m(x)`. -/
  detailed_balance : ∀ F : X → maps → ℝ,
    ∑ x : X, ∑ δ : maps, F x δ * c x δ * G.m x =
      ∑ x : X, ∑ δ : maps, F (δ.1 x) (inv δ) * c x δ * G.m x

section MappingRepTheory

variable {X : Type*} [Fintype X] {G : FiniteWeightedGraph X}

namespace MappingRepresentation

/-- Existence and uniqueness of `δ⁻¹ ∈ Γ` for every `δ ∈ Γ`. -/
theorem existsUnique_inv (M : MappingRepresentation G) (δ : M.maps) :
    ∃! γ : M.maps, ∀ x : X, 0 < M.c x δ → γ.1 (δ.1 x) = x :=
  ⟨M.inv δ, M.inv_apply δ, M.inv_unique δ⟩

/-- Construct a `MappingRepresentation G` directly from existence-and-uniqueness `∃! δ⁻¹`. -/
noncomputable def ofExistsUnique (maps : Finset (X → X)) (c : X → maps → ℝ)
    (c_nonneg : ∀ (x : X) (δ : maps), 0 ≤ c x δ)
    (laplacian_eq : ∀ (f : VertexL2 G) (x : X),
      G.laplacian f x = ∑ δ : maps, (c x δ : ℂ) * dirGrad δ.1 f x)
    (h_inv : ∀ δ : maps, ∃! γ : maps, ∀ x : X, 0 < c x δ → γ.1 (δ.1 x) = x)
    (detailed_balance : ∀ F : X → maps → ℝ,
      ∑ x : X, ∑ δ : maps, F x δ * c x δ * G.m x =
        ∑ x : X, ∑ δ : maps, F (δ.1 x) (h_inv δ).choose * c x δ * G.m x) :
    MappingRepresentation G where
  maps := maps; c := c; inv δ := (h_inv δ).choose
  c_nonneg := c_nonneg; laplacian_eq := laplacian_eq
  inv_apply δ := (h_inv δ).choose_spec.1; inv_unique δ γ hγ := (h_inv δ).choose_spec.2 γ hγ
  detailed_balance := detailed_balance

theorem c_eq_zero_of_not_pos (M : MappingRepresentation G) {x : X} {δ : M.maps}
    (h : ¬ 0 < M.c x δ) : M.c x δ = 0 := le_antisymm (not_lt.mp h) (M.c_nonneg x δ)

/-- Joint weight `w(x, δ) = c(x, δ) m(x)` on `X × Γ`. -/
def w (M : MappingRepresentation G) (x : X) (δ : M.maps) : ℝ := M.c x δ * G.m x
theorem w_def (M : MappingRepresentation G) (x : X) (δ : M.maps) :
    M.w x δ = M.c x δ * G.m x := rfl
@[simp, grind =] theorem w_apply (M : MappingRepresentation G) (x : X) (δ : M.maps) :
    M.w x δ = M.c x δ * G.m x := rfl
theorem w_nonneg (M : MappingRepresentation G) (x : X) (δ : M.maps) : 0 ≤ M.w x δ :=
  mul_nonneg (M.c_nonneg x δ) (G.m_nonneg x)
theorem w_pos_iff (M : MappingRepresentation G) (x : X) (δ : M.maps) :
    0 < M.w x δ ↔ 0 < M.c x δ := mul_pos_iff_of_pos_right (G.m_pos x)
theorem w_eq_zero_of_not_pos (M : MappingRepresentation G) {x : X} {δ : M.maps}
    (h : ¬ 0 < M.c x δ) : M.w x δ = 0 := by rw [w_def, M.c_eq_zero_of_not_pos h, zero_mul]

/-- Real-valued graph Laplacian decomposition `(L_ℝ g)(x) = ∑_{δ ∈ Γ} c(x, δ) (g(x) - g(δ x))`. -/
theorem laplacianReal_eq (M : MappingRepresentation G) (g : X → ℝ) (x : X) :
    G.laplacianReal g x = ∑ δ : M.maps, M.c x δ * (g x - g (δ.1 x)) := by
  have h := DFunLike.congr_fun (G.ofReal_laplacianReal g) x
  rw [VertexL2.ofReal_apply, M.laplacian_eq] at h
  simpa [dirGrad_apply] using congrArg Complex.re h

/-- Complex-valued detailed balance identity with respect to `w(x, δ) = c(x, δ) m(x)`. -/
theorem detailed_balance_complex (M : MappingRepresentation G) (F : X → M.maps → ℂ) :
    ∑ x : X, ∑ δ : M.maps, F x δ * (M.w x δ : ℂ) =
      ∑ x : X, ∑ δ : M.maps, F (δ.1 x) (M.inv δ) * (M.w x δ : ℂ) :=
  Complex.ext (by simpa [w_def, mul_assoc] using M.detailed_balance fun x δ ↦ (F x δ).re)
    (by simpa [w_def, mul_assoc] using M.detailed_balance fun x δ ↦ (F x δ).im)

/-- Positivity of `c(x, δ)` propagates to the reversed transition `(δ x, δ⁻¹)` by detailed balance.
-/
theorem c_pos_inv (M : MappingRepresentation G) {x : X} {δ : M.maps} (h : 0 < M.c x δ) :
    0 < M.c (δ.1 x) (M.inv δ) := by
  classical
  let F : X → M.maps → ℝ := fun y γ ↦ if y = δ.1 x ∧ γ = M.inv δ then 1 else 0
  have hdb := M.detailed_balance F
  have hlhs : (∑ y : X, ∑ γ : M.maps, F y γ * M.c y γ * G.m y) =
      M.c (δ.1 x) (M.inv δ) * G.m (δ.1 x) := by
    rw [Finset.sum_eq_single (δ.1 x)
      (fun y _ hy ↦ Finset.sum_eq_zero fun γ _ ↦ by simp [F, hy])
      (fun habs ↦ absurd (Finset.mem_univ _) habs),
      Finset.sum_eq_single (M.inv δ) (fun γ _ hγ ↦ by simp [F, hγ])
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    simp [F]
  have hrhs_ge : M.c x δ * G.m x ≤
      ∑ y : X, ∑ γ : M.maps, F (γ.1 y) (M.inv γ) * M.c y γ * G.m y := by
    have h1 : M.c x δ * G.m x ≤
        ∑ γ : M.maps, F (γ.1 x) (M.inv γ) * M.c x γ * G.m x := by
      simpa [F] using Finset.single_le_sum
        (f := fun γ : M.maps ↦ F (γ.1 x) (M.inv γ) * M.c x γ * G.m x)
        (fun γ _ ↦ mul_nonneg (mul_nonneg (by dsimp [F]; split_ifs <;> norm_num)
          (M.c_nonneg x γ)) (G.m_nonneg x)) (Finset.mem_univ δ)
    exact h1.trans (Finset.single_le_sum
      (f := fun y : X ↦ ∑ γ : M.maps, F (γ.1 y) (M.inv γ) * M.c y γ * G.m y)
      (fun y _ ↦ Finset.sum_nonneg fun γ _ ↦ mul_nonneg (mul_nonneg
        (by dsimp [F]; split_ifs <;> norm_num) (M.c_nonneg y γ)) (G.m_nonneg y))
      (Finset.mem_univ x))
  exact (mul_pos_iff_of_pos_right (G.m_pos (δ.1 x))).mp
    (by linarith [mul_pos h (G.m_pos x), hlhs, hdb])

/-- For `x ≠ y`, the edge weight `b(x, y)` equals the sum of `w(x, δ)` over `δ` sending `x` to `y`.
-/
theorem b_eq_sum_w_of_ne (M : MappingRepresentation G) {x y : X} (hxy : x ≠ y) :
    G.b x y =
      ∑ δ : M.maps, @ite ℝ (δ.1 x = y) (Classical.propDecidable _) (M.w x δ) 0 := by
  classical
  let f : VertexL2 G := VertexL2.basis G y
  have hL1 : G.laplacian f x = -(G.m x : ℂ)⁻¹ * (G.b x y : ℂ) := by
    rw [FiniteWeightedGraph.laplacian_apply, Finset.sum_eq_single y
      (fun z _ hzy ↦ by simp [f, VertexL2.basis_apply_ne G hxy, VertexL2.basis_apply_ne G hzy])
      (fun habs ↦ absurd (Finset.mem_univ y) habs)]
    simp [f, VertexL2.basis_apply_ne G hxy]
  have hL2 : G.laplacian f x = -∑ δ : M.maps, if δ.1 x = y then (M.c x δ : ℂ) else 0 := by
    rw [M.laplacian_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [dirGrad_apply, VertexL2.basis_apply_ne G hxy]
    by_cases hδ : δ.1 x = y <;> simp [f, hδ, VertexL2.basis_apply_ne]
  have hm : (G.m x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.m_ne_zero x)
  have hEqC : (G.b x y : ℂ) =
      (G.m x : ℂ) * ∑ δ : M.maps, if δ.1 x = y then (M.c x δ : ℂ) else 0 := by
    have hmul := congrArg (fun z : ℂ ↦ -(G.m x : ℂ) * z) (hL1.symm.trans hL2)
    dsimp at hmul
    rwa [show -(G.m x : ℂ) * (-(G.m x : ℂ)⁻¹ * (G.b x y : ℂ)) = (G.b x y : ℂ) by
      field_simp [hm], neg_mul_neg] at hmul
  have hre := congrArg Complex.re hEqC
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum] at hre
  exact hre.trans (Finset.sum_congr rfl fun δ _ ↦ by split_ifs <;> simp [mul_comm])

theorem b_pos_of_c_pos_of_ne (M : MappingRepresentation G) {x : X} {δ : M.maps}
    (hne : δ.1 x ≠ x) (hc : 0 < M.c x δ) : 0 < G.b x (δ.1 x) := by
  classical
  rw [M.b_eq_sum_w_of_ne hne.symm]
  exact lt_of_lt_of_le (by simpa using (M.w_pos_iff x δ).mpr hc) (Finset.single_le_sum
    (fun γ _ ↦ by split_ifs; exacts [M.w_nonneg x γ, le_rfl]) (Finset.mem_univ δ))

end MappingRepresentation

/-! ### Weighted mapping Hilbert space `MappingL2` (`ℓ²(X × Γ, w/2)`) -/

/-- Support `{ (x, δ) ∈ X × Γ | 0 < c(x, δ) }` of a mapping representation `M`. -/
abbrev MappingSupport (M : MappingRepresentation G) : Type _ :=
  {p : X × M.maps // 0 < M.c p.1 p.2}

/-- The complex Hilbert space `ℓ²(X × Γ, w/2)` represented on `MappingSupport M`. -/
structure MappingL2 (M : MappingRepresentation G) where
  /-- Underlying function on positively weighted vertex-map pairs. -/ toFun : MappingSupport M → ℂ

namespace MappingL2

instance (M : MappingRepresentation G) : FunLike (MappingL2 M) (MappingSupport M) ℂ where
  coe := MappingL2.toFun; coe_injective := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl
@[ext] theorem ext {M : MappingRepresentation G} {ξ η : MappingL2 M}
    (h : ∀ p, ξ p = η p) : ξ = η := DFunLike.ext ξ η h
@[simp] theorem coe_mk (M : MappingRepresentation G) (ξ : MappingSupport M → ℂ)
    (p : MappingSupport M) : (⟨ξ⟩ : MappingL2 M) p = ξ p := rfl

/-- Pointwise evaluation of `ξ : MappingL2 M` on `(x, δ)`, returning `0` when `c(x, δ) = 0`. -/
noncomputable def eval {M : MappingRepresentation G} (ξ : MappingL2 M) (x : X)
    (δ : M.maps) : ℂ := by
  classical exact if h : 0 < M.c x δ then ξ ⟨(x, δ), h⟩ else 0
theorem eval_def {M : MappingRepresentation G} (ξ : MappingL2 M) (x : X) (δ : M.maps) :
    ξ.eval x δ = @dite _ (0 < M.c x δ) (Classical.propDecidable _)
      (fun h ↦ ξ ⟨(x, δ), h⟩) (fun _ ↦ 0) := rfl
theorem eval_of_pos {M : MappingRepresentation G} (ξ : MappingL2 M) {x : X} {δ : M.maps}
    (h : 0 < M.c x δ) : ξ.eval x δ = ξ ⟨(x, δ), h⟩ := by classical simp [eval, h]
theorem eval_of_not_pos {M : MappingRepresentation G} (ξ : MappingL2 M) {x : X} {δ : M.maps}
    (h : ¬ 0 < M.c x δ) : ξ.eval x δ = 0 := by classical simp [eval, h]

/-- Construct a `MappingL2 M` element from `X → M.maps → ℂ` by restricting to `MappingSupport M`. -/
def ofFun (M : MappingRepresentation G) (φ : X → M.maps → ℂ) : MappingL2 M :=
  ⟨fun p ↦ φ p.1.1 p.1.2⟩
@[simp, grind =] theorem ofFun_apply (M : MappingRepresentation G) (φ : X → M.maps → ℂ)
    (p : MappingSupport M) : ofFun M φ p = φ p.1.1 p.1.2 := rfl
theorem ext_eval {M : MappingRepresentation G} {ξ η : MappingL2 M}
    (h : ∀ x δ, ξ.eval x δ = η.eval x δ) : ξ = η := by
  refine ext fun ⟨⟨x, δ⟩, hpos⟩ ↦ ?_
  have hx := h x δ; rwa [eval_of_pos _ hpos, eval_of_pos _ hpos] at hx

/-- Canonical isometric embedding of `MappingL2 M` into `EuclideanSpace ℂ (X × M.maps)`. -/
noncomputable def toEuclidean (M : MappingRepresentation G) (ξ : MappingL2 M) :
    EuclideanSpace ℂ (X × M.maps) :=
  WithLp.toLp 2 (fun p ↦ (Real.sqrt (M.w p.1 p.2 / 2) : ℂ) * ξ.eval p.1 p.2)

theorem toEuclidean_injective (M : MappingRepresentation G) :
    Function.Injective (toEuclidean M) := fun _ _ h ↦ ext fun ⟨⟨x, δ⟩, hpos⟩ ↦ by
  have heval := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (half_pos ((M.w_pos_iff x δ).mpr hpos))).ne')
    (congrFun (congrArg WithLp.ofLp h) (x, δ))
  rwa [eval_of_pos _ hpos, eval_of_pos _ hpos] at heval

theorem toEuclidean_inner (M : MappingRepresentation G) (ξ η : MappingL2 M) :
    ⟪toEuclidean M ξ, toEuclidean M η⟫_ℂ =
      (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps, star (ξ.eval x δ) * η.eval x δ * (M.w x δ : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  change ((Real.sqrt (M.w x δ / 2) : ℂ) * η.eval x δ) *
      star ((Real.sqrt (M.w x δ / 2) : ℂ) * ξ.eval x δ) = _
  have hsq : (Real.sqrt (M.w x δ / 2) : ℂ) * (Real.sqrt (M.w x δ / 2) : ℂ) =
      (M.w x δ / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (M.w_nonneg x δ) zero_le_two),
      Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc _ = (starRingEnd ℂ) (ξ.eval x δ) * η.eval x δ *
        ((Real.sqrt (M.w x δ / 2) : ℂ) * (Real.sqrt (M.w x δ / 2) : ℂ)) := by ring
    _ = _ := by rw [hsq, ← Complex.star_def]; ring

private theorem eval_add_aux {M : MappingRepresentation G} (ξ η : MappingL2 M) (x : X)
    (δ : M.maps) : (⟨ξ.toFun + η.toFun⟩ : MappingL2 M).eval x δ = ξ.eval x δ + η.eval x δ := by
  by_cases h : 0 < M.c x δ
  · rw [eval_of_pos _ h, eval_of_pos _ h, eval_of_pos _ h]; rfl
  · rw [eval_of_not_pos _ h, eval_of_not_pos _ h, eval_of_not_pos _ h, add_zero]

private theorem eval_smul_aux {M : MappingRepresentation G} (a : ℂ) (ξ : MappingL2 M) (x : X)
    (δ : M.maps) : (⟨a • ξ.toFun⟩ : MappingL2 M).eval x δ = a * ξ.eval x δ := by
  by_cases h : 0 < M.c x δ
  · rw [eval_of_pos _ h, eval_of_pos _ h]; rfl
  · rw [eval_of_not_pos _ h, eval_of_not_pos _ h, mul_zero]

noncomputable instance (M : MappingRepresentation G) : NormedAddCommGroup (MappingL2 M) where
  zero := ⟨0⟩; add ξ η := ⟨ξ.1 + η.1⟩; neg ξ := ⟨-ξ.1⟩; sub ξ η := ⟨ξ.1 - η.1⟩
  nsmul n ξ := ⟨n • ξ.1⟩; zsmul n ξ := ⟨n • ξ.1⟩
  add_assoc ξ η ζ := congrArg mk (add_assoc ξ.1 η.1 ζ.1); zero_add ξ := congrArg mk (zero_add ξ.1)
  add_zero ξ := congrArg mk (add_zero ξ.1); nsmul_zero ξ := congrArg mk (zero_nsmul ξ.1)
  nsmul_succ n ξ := congrArg mk (succ_nsmul ξ.1 n); zsmul_zero' ξ := congrArg mk (zero_zsmul ξ.1)
  zsmul_succ' n ξ := (by
    cases ξ; refine congrArg mk ?_; change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n ξ := (by
    cases ξ; refine congrArg mk ?_; change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul])
  add_comm ξ η := congrArg mk (add_comm ξ.1 η.1)
  sub_eq_add_neg ξ η := congrArg mk (sub_eq_add_neg ξ.1 η.1)
  neg_add_cancel ξ := congrArg mk (neg_add_cancel ξ.1)
  norm ξ := ‖toEuclidean M ξ‖; dist ξ η := dist (toEuclidean M ξ) (toEuclidean M η)
  edist ξ η := edist (toEuclidean M ξ) (toEuclidean M η); dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _; dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := toEuclidean_injective M (eq_of_dist_eq_zero h)
  dist_eq ξ η := by
    change dist (toEuclidean M ξ) (toEuclidean M η) = ‖toEuclidean M ⟨-ξ.1 + η.1⟩‖
    rw [dist_comm, dist_eq_norm]; congr 1; ext ⟨x, δ⟩
    change (toEuclidean M η).ofLp (x, δ) - (toEuclidean M ξ).ofLp (x, δ) =
      (Real.sqrt (M.w x δ / 2) : ℂ) * (⟨-ξ.1 + η.1⟩ : MappingL2 M).eval x δ
    by_cases h : 0 < M.c x δ
    · simp only [toEuclidean]; rw [eval_of_pos _ h, eval_of_pos _ h, eval_of_pos _ h]
      change _ = (Real.sqrt (M.w x δ / 2) : ℂ) * (-ξ _ + η _); ring
    · simp [toEuclidean, eval_of_not_pos _ h]

instance (M : MappingRepresentation G) : SMul ℂ (MappingL2 M) where smul a ξ := ⟨a • ξ.1⟩
noncomputable instance (M : MappingRepresentation G) : Inner ℂ (MappingL2 M) where
  inner ξ η :=
    (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps, star (ξ.eval x δ) * η.eval x δ * (M.w x δ : ℂ)

noncomputable instance (M : MappingRepresentation G) : InnerProductSpace ℂ (MappingL2 M) where
  one_smul ξ := congrArg mk (one_smul ℂ ξ.1); mul_smul a b ξ := congrArg mk (mul_smul a b ξ.1)
  smul_zero a := congrArg mk (smul_zero a); smul_add a ξ η := congrArg mk (smul_add a ξ.1 η.1)
  add_smul a b ξ := congrArg mk (add_smul a b ξ.1); zero_smul ξ := congrArg mk (zero_smul ℂ ξ.1)
  norm_smul_le a ξ := (by
    change ‖toEuclidean M ⟨a • ξ.1⟩‖ ≤ ‖a‖ * ‖toEuclidean M ξ‖
    have hsm : toEuclidean M ⟨a • ξ.1⟩ = a • toEuclidean M ξ := by
      ext ⟨x, δ⟩; change (Real.sqrt (M.w x δ / 2) : ℂ) * (⟨a • ξ.1⟩ : MappingL2 M).eval x δ =
        a * ((Real.sqrt (M.w x δ / 2) : ℂ) * ξ.eval x δ); rw [eval_smul_aux]; ring
    rw [hsm]; exact norm_smul_le a _)
  norm_sq_eq_re_inner ξ := (by
    change ‖toEuclidean M ξ‖ ^ 2 = RCLike.re
      ((1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps, star (ξ.eval x δ) * ξ.eval x δ * (M.w x δ : ℂ))
    rw [← toEuclidean_inner, norm_sq_eq_re_inner (𝕜 := ℂ)])
  conj_inner_symm ξ η := (by
    change star ((1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps,
      star (η.eval x δ) * ξ.eval x δ * (M.w x δ : ℂ)) = _
    rw [Complex.star_def, map_mul, show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by
      simp only [one_div, map_inv₀, map_ofNat]]
    congr 1; simp_rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun δ _ ↦ by simp [mul_comm])
  add_left ξ₁ ξ₂ η := (by
    change (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps,
        star ((⟨ξ₁.1 + ξ₂.1⟩ : MappingL2 M).eval x δ) * η.eval x δ * (M.w x δ : ℂ) =
      (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps, star (ξ₁.eval x δ) * η.eval x δ * (M.w x δ : ℂ) +
      (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps, star (ξ₂.eval x δ) * η.eval x δ * (M.w x δ : ℂ)
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun δ _ ↦ by rw [eval_add_aux, star_add]; ring)
  smul_left ξ η a := by
    change (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps,
        star ((⟨a • ξ.1⟩ : MappingL2 M).eval x δ) * η.eval x δ * (M.w x δ : ℂ) =
      star a * ((1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps,
        star (ξ.eval x δ) * η.eval x δ * (M.w x δ : ℂ))
    rw [mul_left_comm (star a) (1 / 2 : ℂ)]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ ↦ by rw [eval_smul_aux, star_mul]; ring

@[simp, grind =] theorem zero_apply (M : MappingRepresentation G) (p : MappingSupport M) :
    (0 : MappingL2 M) p = 0 := rfl
@[simp, grind =] theorem add_apply (M : MappingRepresentation G) (ξ η : MappingL2 M)
    (p : MappingSupport M) : (ξ + η) p = ξ p + η p := rfl
@[simp, grind =] theorem neg_apply (M : MappingRepresentation G) (ξ : MappingL2 M)
    (p : MappingSupport M) : (-ξ) p = -ξ p := rfl
@[simp, grind =] theorem sub_apply (M : MappingRepresentation G) (ξ η : MappingL2 M)
    (p : MappingSupport M) : (ξ - η) p = ξ p - η p := rfl
@[simp, grind =] theorem smul_apply (M : MappingRepresentation G) (a : ℂ) (ξ : MappingL2 M)
    (p : MappingSupport M) : (a • ξ) p = a * ξ p := rfl
@[simp, grind =] theorem eval_zero (M : MappingRepresentation G) (x : X) (δ : M.maps) :
    (0 : MappingL2 M).eval x δ = 0 := by by_cases h : 0 < M.c x δ <;> simp [eval, h]
@[simp, grind =] theorem eval_add (M : MappingRepresentation G) (ξ η : MappingL2 M) (x : X)
    (δ : M.maps) : (ξ + η).eval x δ = ξ.eval x δ + η.eval x δ := eval_add_aux ξ η x δ
@[simp, grind =] theorem eval_neg (M : MappingRepresentation G) (ξ : MappingL2 M) (x : X)
    (δ : M.maps) : (-ξ).eval x δ = -ξ.eval x δ := by
  by_cases h : 0 < M.c x δ
  · rw [eval_of_pos _ h, eval_of_pos _ h, neg_apply]
  · rw [eval_of_not_pos _ h, eval_of_not_pos _ h, neg_zero]
@[simp, grind =] theorem eval_sub (M : MappingRepresentation G) (ξ η : MappingL2 M) (x : X)
    (δ : M.maps) : (ξ - η).eval x δ = ξ.eval x δ - η.eval x δ := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]
@[simp, grind =] theorem eval_smul (M : MappingRepresentation G) (a : ℂ) (ξ : MappingL2 M)
    (x : X) (δ : M.maps) : (a • ξ).eval x δ = a * ξ.eval x δ := eval_smul_aux a ξ x δ

theorem inner_eq (M : MappingRepresentation G) (ξ η : MappingL2 M) :
    ⟪ξ, η⟫_ℂ =
      (1 / 2 : ℂ) * ∑ x : X, ∑ δ : M.maps, star (ξ.eval x δ) * η.eval x δ * (M.w x δ : ℂ) := rfl

/-- Isometric linear embedding `MappingL2 M →ₗᵢ[ℂ] EuclideanSpace ℂ (X × M.maps)`. -/
noncomputable def toEuclideanIsometry (M : MappingRepresentation G) :
    MappingL2 M →ₗᵢ[ℂ] EuclideanSpace ℂ (X × M.maps) where
  toFun := toEuclidean M
  map_add' ξ η := by ext ⟨x, δ⟩; simp [toEuclidean, PiLp.add_apply, mul_add]
  map_smul' a ξ := by
    ext ⟨x, δ⟩; simp only [toEuclidean, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (Real.sqrt (M.w x δ / 2) : ℂ) * (a • ξ).eval x δ =
      a * ((Real.sqrt (M.w x δ / 2) : ℂ) * ξ.eval x δ)
    rw [eval_smul]; ring
  norm_map' _ := rfl

noncomputable instance (M : MappingRepresentation G) : FiniteDimensional ℂ (MappingL2 M) :=
  Module.Finite.of_injective (toEuclideanIsometry M).toLinearMap (toEuclideanIsometry M).injective
noncomputable instance (M : MappingRepresentation G) : CompleteSpace (MappingL2 M) :=
  FiniteDimensional.completeSpace ℂ (MappingL2 M)

end MappingL2

/-! ### Isometric intertwining embedding `V` and mapping-space calculus -/

namespace MappingRepresentation

/-- Linear map `V : ℓ²(X × X, b/2) → ℓ²(X × Γ, w/2)` given by `(V ξ)(x, δ) = ξ(x, δ(x))`. -/
noncomputable def edgeToMap (M : MappingRepresentation G) : EdgeL2 G →ₗ[ℂ] MappingL2 M where
  toFun ξ := ⟨fun p ↦ ξ.eval p.1.1 (p.1.2.1 p.1.1)⟩
  map_add' _ _ := MappingL2.ext fun _ ↦ by simp
  map_smul' _ _ := MappingL2.ext fun _ ↦ by simp
theorem edgeToMap_def (M : MappingRepresentation G) (ξ : EdgeL2 G) (p : MappingSupport M) :
    M.edgeToMap ξ p = ξ.eval p.1.1 (p.1.2.1 p.1.1) := rfl
@[simp, grind =] theorem edgeToMap_apply (M : MappingRepresentation G) (ξ : EdgeL2 G)
    (p : MappingSupport M) : M.edgeToMap ξ p = ξ.eval p.1.1 (p.1.2.1 p.1.1) := rfl
theorem edgeToMap_eval_of_pos (M : MappingRepresentation G) (ξ : EdgeL2 G) {x : X} {δ : M.maps}
    (h : 0 < M.c x δ) : (M.edgeToMap ξ).eval x δ = ξ.eval x (δ.1 x) := by
  rw [MappingL2.eval_of_pos _ h, edgeToMap_apply]

/-- Inner-product preservation `⟪V ξ, V η⟫_{w/2} = ⟪ξ, η⟫_{b/2}` for `V = M.edgeToMap`. -/
theorem inner_edgeToMap (M : MappingRepresentation G) (ξ η : EdgeL2 G) :
    ⟪M.edgeToMap ξ, M.edgeToMap η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  classical
  rw [MappingL2.inner_eq, EdgeL2.inner_eq]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : (∑ δ : M.maps,
        star ((M.edgeToMap ξ).eval x δ) * (M.edgeToMap η).eval x δ * (M.w x δ : ℂ)) =
      ∑ δ : M.maps, star (ξ.eval x (δ.1 x)) * η.eval x (δ.1 x) * (M.w x δ : ℂ) :=
    Finset.sum_congr rfl fun δ _ ↦ by
      by_cases hc : 0 < M.c x δ
      · rw [M.edgeToMap_eval_of_pos ξ hc, M.edgeToMap_eval_of_pos η hc]
      · rw [M.w_eq_zero_of_not_pos hc]; simp
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun δ : M.maps ↦ δ.1 x)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    have h0 : ξ.eval x x = 0 := EdgeL2.eval_of_not_pos ξ (by simp [G.b_diag x])
    rw [Finset.sum_eq_zero fun δ hδ ↦ by rw [(Finset.mem_filter.mp hδ).2, h0]; simp]; simp [h0]
  · have hsum : (∑ δ ∈ Finset.univ.filter (fun δ : M.maps ↦ δ.1 x = y),
          star (ξ.eval x (δ.1 x)) * η.eval x (δ.1 x) * (M.w x δ : ℂ)) =
        star (ξ.eval x y) * η.eval x y *
          ∑ δ ∈ Finset.univ.filter (fun δ : M.maps ↦ δ.1 x = y), (M.w x δ : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ hδ ↦ by rw [(Finset.mem_filter.mp hδ).2]
    rw [hsum, ← Complex.ofReal_sum, Finset.sum_filter]
    congr 1; exact_mod_cast (M.b_eq_sum_w_of_ne hxy).symm

/-- Bundled linear isometry `V : EdgeL2 G →ₗᵢ[ℂ] MappingL2 M`. -/
noncomputable def edgeToMapIsometry (M : MappingRepresentation G) :
    EdgeL2 G →ₗᵢ[ℂ] MappingL2 M where
  toLinearMap := M.edgeToMap
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), M.inner_edgeToMap]

/-- `V : ℓ²(X × X, b/2) → ℓ²(X × Γ, w/2)` is an isometry. -/
theorem edgeToMap_isometry (M : MappingRepresentation G) : Isometry M.edgeToMap :=
  M.edgeToMapIsometry.isometry

@[simp, grind =] theorem edgeToMap_adjoint_comp_edgeToMap (M : MappingRepresentation G) :
    M.edgeToMap.adjoint.comp M.edgeToMap = LinearMap.id := by
  refine LinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.id_apply, M.inner_edgeToMap]

@[simp, grind =] theorem edgeToMap_adjoint_edgeToMap (M : MappingRepresentation G)
    (ξ : EdgeL2 G) : M.edgeToMap.adjoint (M.edgeToMap ξ) = ξ :=
  LinearMap.congr_fun M.edgeToMap_adjoint_comp_edgeToMap ξ

/-- Mapping-space gradient `∇ : ℓ²(X, m) → ℓ²(X × Γ, w/2)` defined by `(∇ f)(x, δ) = ∇_δ f(x)`. -/
def mapGrad (M : MappingRepresentation G) : VertexL2 G →ₗ[ℂ] MappingL2 M where
  toFun f := ⟨fun p ↦ dirGrad p.1.2.1 f p.1.1⟩
  map_add' f g := MappingL2.ext fun p ↦ by
    change (f p.1.1 + g p.1.1) - (f (p.1.2.1 p.1.1) + g (p.1.2.1 p.1.1)) =
      (f p.1.1 - f (p.1.2.1 p.1.1)) + (g p.1.1 - g (p.1.2.1 p.1.1)); ring
  map_smul' a f := MappingL2.ext fun p ↦ by
    change a * f p.1.1 - a * f (p.1.2.1 p.1.1) = a * (f p.1.1 - f (p.1.2.1 p.1.1)); ring
theorem mapGrad_def (M : MappingRepresentation G) (f : VertexL2 G) (p : MappingSupport M) :
    M.mapGrad f p = dirGrad p.1.2.1 f p.1.1 := rfl
@[simp, grind =] theorem mapGrad_apply (M : MappingRepresentation G) (f : VertexL2 G)
    (p : MappingSupport M) : M.mapGrad f p = dirGrad p.1.2.1 f p.1.1 := rfl
theorem mapGrad_eval_of_pos (M : MappingRepresentation G) (f : VertexL2 G) {x : X} {δ : M.maps}
    (h : 0 < M.c x δ) : (M.mapGrad f).eval x δ = dirGrad δ.1 f x := by
  rw [MappingL2.eval_of_pos _ h, mapGrad_apply]

/-- Single-direction gradient operator `∇_δ : ℓ²(X, m) → ℓ²(X × Γ, w/2)` supported on fiber `δ`. -/
noncomputable def dirGradOp (M : MappingRepresentation G) (δ : M.maps) :
    VertexL2 G →ₗ[ℂ] MappingL2 M where
  toFun f := ⟨fun p ↦ by classical exact if p.1.2 = δ then dirGrad δ.1 f p.1.1 else 0⟩
  map_add' f g := MappingL2.ext fun p ↦ by
    classical
    change (if p.1.2 = δ then (f p.1.1 + g p.1.1) - (f (δ.1 p.1.1) + g (δ.1 p.1.1)) else 0) =
      (if p.1.2 = δ then f p.1.1 - f (δ.1 p.1.1) else 0) +
        (if p.1.2 = δ then g p.1.1 - g (δ.1 p.1.1) else 0)
    split_ifs <;> ring
  map_smul' a f := MappingL2.ext fun p ↦ by
    classical
    change (if p.1.2 = δ then a * f p.1.1 - a * f (δ.1 p.1.1) else 0) =
      a * (if p.1.2 = δ then f p.1.1 - f (δ.1 p.1.1) else 0)
    split_ifs <;> ring

theorem dirGradOp_eval_self_of_pos (M : MappingRepresentation G) (δ : M.maps) (f : VertexL2 G)
    {x : X} (h : 0 < M.c x δ) : (M.dirGradOp δ f).eval x δ = dirGrad δ.1 f x := by
  classical simp [MappingL2.eval_of_pos _ h, dirGradOp]

theorem dirGradOp_eval_of_ne (M : MappingRepresentation G) {δ γ : M.maps} (h : γ ≠ δ)
    (f : VertexL2 G) (x : X) : (M.dirGradOp δ f).eval x γ = 0 := by
  classical
  by_cases hc : 0 < M.c x γ
  · simp [MappingL2.eval_of_pos _ hc, dirGradOp, h]
  · exact MappingL2.eval_of_not_pos _ hc

theorem sum_dirGradOp_eq_mapGrad (M : MappingRepresentation G) :
    (∑ δ : M.maps, M.dirGradOp δ) = M.mapGrad := by
  classical
  refine LinearMap.ext fun f ↦ MappingL2.ext fun ⟨⟨x, γ⟩, hc⟩ ↦ ?_
  let ev : MappingL2 M →ₗ[ℂ] ℂ :=
    { toFun := fun ξ ↦ ξ.eval x γ, map_add' := fun _ _ ↦ MappingL2.eval_add _ _ _ _ _,
      map_smul' := fun _ _ ↦ MappingL2.eval_smul _ _ _ _ _ }
  rw [LinearMap.sum_apply, ← MappingL2.eval_of_pos _ hc,
    show (∑ δ : M.maps, M.dirGradOp δ f).eval x γ = ∑ δ : M.maps, (M.dirGradOp δ f).eval x γ from
      map_sum ev (fun δ ↦ M.dirGradOp δ f) Finset.univ,
    Finset.sum_eq_single γ (fun δ _ hδ ↦ M.dirGradOp_eval_of_ne hδ.symm f x)
      (fun habs ↦ absurd (Finset.mem_univ γ) habs),
    M.dirGradOp_eval_self_of_pos γ f hc, mapGrad_apply]

/-- Pointwise multiplication operator `(φ · ξ)(x, δ) = φ(x, δ) ξ(x, δ)` on `MappingL2 M`. -/
def mapMul (M : MappingRepresentation G) (φ : X → M.maps → ℂ) :
    MappingL2 M →ₗ[ℂ] MappingL2 M where
  toFun ξ := ⟨fun p ↦ φ p.1.1 p.1.2 * ξ p⟩
  map_add' _ _ := MappingL2.ext fun _ ↦ by simp [mul_add]
  map_smul' a ξ := MappingL2.ext fun p ↦ by
    change φ p.1.1 p.1.2 * (a * ξ p) = a * (φ p.1.1 p.1.2 * ξ p); ring
theorem mapMul_def (M : MappingRepresentation G) (φ : X → M.maps → ℂ) (ξ : MappingL2 M)
    (p : MappingSupport M) : M.mapMul φ ξ p = φ p.1.1 p.1.2 * ξ p := rfl
@[simp, grind =] theorem mapMul_apply (M : MappingRepresentation G) (φ : X → M.maps → ℂ)
    (ξ : MappingL2 M) (p : MappingSupport M) : M.mapMul φ ξ p = φ p.1.1 p.1.2 * ξ p := rfl
@[simp, grind =] theorem mapMul_eval (M : MappingRepresentation G) (φ : X → M.maps → ℂ)
    (ξ : MappingL2 M) (x : X) (δ : M.maps) :
    (M.mapMul φ ξ).eval x δ = φ x δ * ξ.eval x δ := by
  by_cases h : 0 < M.c x δ
  · rw [MappingL2.eval_of_pos _ h, MappingL2.eval_of_pos _ h, mapMul_apply]
  · rw [MappingL2.eval_of_not_pos _ h, MappingL2.eval_of_not_pos _ h, mul_zero]

/-- Conjugate-linear involution `(J ξ)(x, δ) = -conj(ξ(δ x, δ⁻¹))` on `MappingL2 M`. -/
def mapInvolution (M : MappingRepresentation G) : MappingL2 M →ₗ⋆[ℂ] MappingL2 M where
  toFun ξ := ⟨fun p ↦ -star (ξ ⟨(p.1.2.1 p.1.1, M.inv p.1.2), M.c_pos_inv p.2⟩)⟩
  map_add' ξ η := MappingL2.ext fun p ↦ by
    change -star (ξ _ + η _) = -star (ξ _) + -star (η _); rw [star_add, neg_add]
  map_smul' a ξ := MappingL2.ext fun p ↦ by
    change -star (a * ξ _) = starRingEnd ℂ a * -star (ξ _)
    rw [star_mul, Complex.star_def, mul_neg]; exact congrArg Neg.neg (mul_comm _ _)
theorem mapInvolution_def (M : MappingRepresentation G) (ξ : MappingL2 M) (p : MappingSupport M) :
    M.mapInvolution ξ p = -star (ξ ⟨(p.1.2.1 p.1.1, M.inv p.1.2), M.c_pos_inv p.2⟩) := rfl
@[simp, grind =] theorem mapInvolution_apply (M : MappingRepresentation G) (ξ : MappingL2 M)
    {x : X} {δ : M.maps} (h : 0 < M.c x δ) :
    M.mapInvolution ξ ⟨(x, δ), h⟩ = -star (ξ ⟨(δ.1 x, M.inv δ), M.c_pos_inv h⟩) := rfl
theorem mapInvolution_eval_of_pos (M : MappingRepresentation G) (ξ : MappingL2 M) {x : X}
    {δ : M.maps} (h : 0 < M.c x δ) :
    (M.mapInvolution ξ).eval x δ = -star (ξ.eval (δ.1 x) (M.inv δ)) := by
  rw [MappingL2.eval_of_pos _ h, MappingL2.eval_of_pos _ (M.c_pos_inv h), mapInvolution_apply]

/-- Anti-unitarity `⟪J ξ, J η⟫_{w/2} = ⟪η, ξ⟫_{w/2}` of `mapInvolution` from detailed balance. -/
theorem mapInvolution_antiunitary (M : MappingRepresentation G) (ξ η : MappingL2 M) :
    ⟪M.mapInvolution ξ, M.mapInvolution η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  rw [MappingL2.inner_eq, MappingL2.inner_eq]; congr 1
  have h1 : (∑ x : X, ∑ δ : M.maps,
        star ((M.mapInvolution ξ).eval x δ) * (M.mapInvolution η).eval x δ * (M.w x δ : ℂ)) =
      ∑ x : X, ∑ δ : M.maps,
        star (η.eval (δ.1 x) (M.inv δ)) * ξ.eval (δ.1 x) (M.inv δ) * (M.w x δ : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
      by_cases hc : 0 < M.c x δ
      · rw [M.mapInvolution_eval_of_pos ξ hc, M.mapInvolution_eval_of_pos η hc]; simp [mul_comm]
      · rw [M.w_eq_zero_of_not_pos hc]; simp
  rw [h1, ← M.detailed_balance_complex (fun x δ ↦ star (η.eval x δ) * ξ.eval x δ)]

/-- Bilinear vector carré du champ `vecΓ(ξ, η)(x) = (1 / 2) ∑_{δ ∈ Γ} c(x, δ) conj(ξ(x, δ)) η(x, δ)`
on `MappingL2 M`. -/
noncomputable def mapVecCarreDuChamp (M : MappingRepresentation G) (ξ η : MappingL2 M)
    (x : X) : ℂ :=
  (1 / 2 : ℂ) * ∑ δ : M.maps, (M.c x δ : ℂ) * star (ξ.eval x δ) * η.eval x δ
theorem mapVecCarreDuChamp_def (M : MappingRepresentation G) (ξ η : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp ξ η x =
      (1 / 2 : ℂ) * ∑ δ : M.maps, (M.c x δ : ℂ) * star (ξ.eval x δ) * η.eval x δ := rfl

/-- Diagonal real-valued vector carré du champ `vecΓ(ξ)(x) = (1 / 2) ∑_{δ ∈ Γ} c(x, δ) ‖ξ(x, δ)‖²`
on `MappingL2 M`. -/
noncomputable def mapVecCarreDuChampDiag (M : MappingRepresentation G) (ξ : MappingL2 M)
    (x : X) : ℝ :=
  (1 / 2 : ℝ) * ∑ δ : M.maps, M.c x δ * ‖ξ.eval x δ‖ ^ 2
theorem mapVecCarreDuChampDiag_def (M : MappingRepresentation G) (ξ : MappingL2 M) (x : X) :
    M.mapVecCarreDuChampDiag ξ x = (1 / 2 : ℝ) * ∑ δ : M.maps, M.c x δ * ‖ξ.eval x δ‖ ^ 2 := rfl
theorem mapVecCarreDuChampDiag_nonneg (M : MappingRepresentation G) (ξ : MappingL2 M) (x : X) :
    0 ≤ M.mapVecCarreDuChampDiag ξ x :=
  mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun δ _ ↦ mul_nonneg (M.c_nonneg x δ) (sq_nonneg _))

@[simp, grind =] theorem ofReal_mapVecCarreDuChampDiag (M : MappingRepresentation G)
    (ξ : MappingL2 M) (x : X) :
    (M.mapVecCarreDuChampDiag ξ x : ℂ) = M.mapVecCarreDuChamp ξ ξ x := by
  rw [mapVecCarreDuChampDiag_def, mapVecCarreDuChamp_def]; push_cast; congr 1
  exact Finset.sum_congr rfl fun δ _ ↦ by
    rw [mul_assoc, show (‖ξ.eval x δ‖ ^ 2 : ℂ) = star (ξ.eval x δ) * ξ.eval x δ from
      (Complex.conj_mul' _).symm]

theorem mapVecCarreDuChamp_conj_symm (M : MappingRepresentation G) (ξ η : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp η ξ x = star (M.mapVecCarreDuChamp ξ η x) := by
  rw [mapVecCarreDuChamp_def, mapVecCarreDuChamp_def, Complex.star_def, map_mul,
    show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by simp only [one_div, map_inv₀, map_ofNat], map_sum]
  congr 1; refine Finset.sum_congr rfl fun δ _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- Iterated vector carré du champ
`(1 / 2) (vecΓ(Lvec ξ, ξ) + vecΓ(ξ, Lvec ξ) - L vecΓ(ξ))` on `MappingL2 M`. -/
noncomputable def mapVecCarreDuChamp₂ (M : MappingRepresentation G)
    (Lvec : MappingL2 M →ₗ[ℂ] MappingL2 M) (ξ : MappingL2 M) (x : X) : ℝ :=
  ((1 / 2 : ℂ) * (M.mapVecCarreDuChamp (Lvec ξ) ξ x + M.mapVecCarreDuChamp ξ (Lvec ξ) x -
    G.laplacian (VertexL2.ofReal G (M.mapVecCarreDuChampDiag ξ)) x)).re
theorem mapVecCarreDuChamp₂_def (M : MappingRepresentation G)
    (Lvec : MappingL2 M →ₗ[ℂ] MappingL2 M) (ξ : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp₂ Lvec ξ x =
      ((1 / 2 : ℂ) * (M.mapVecCarreDuChamp (Lvec ξ) ξ x + M.mapVecCarreDuChamp ξ (Lvec ξ) x -
        G.laplacian (VertexL2.ofReal G (M.mapVecCarreDuChampDiag ξ)) x)).re := rfl
theorem mapVecCarreDuChamp₂_eq (M : MappingRepresentation G)
    (Lvec : MappingL2 M →ₗ[ℂ] MappingL2 M) (ξ : MappingL2 M) (x : X) :
    M.mapVecCarreDuChamp₂ Lvec ξ x =
      (M.mapVecCarreDuChamp ξ (Lvec ξ) x).re -
        (1 / 2 : ℝ) * G.laplacianReal (M.mapVecCarreDuChampDiag ξ) x := by
  rw [mapVecCarreDuChamp₂_def, M.mapVecCarreDuChamp_conj_symm ξ (Lvec ξ) x,
    ← G.ofReal_laplacianReal, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    VertexL2.ofReal_apply, Complex.ofReal_re]
  ring

/-- Adjoint duality `⟪f, vecΓ(ξ, η)⟫_m = ⟪(f ⊗ 1) ξ, η⟫_{w/2}` on `MappingL2 M`. -/
theorem inner_mapVecCarreDuChamp (M : MappingRepresentation G) (f : VertexL2 G)
    (ξ η : MappingL2 M) :
    ⟪f, VertexL2.ofFun G (M.mapVecCarreDuChamp ξ η)⟫_ℂ =
      ⟪M.mapMul (fun x _ ↦ f x) ξ, η⟫_ℂ := by
  rw [VertexL2.inner_eq, MappingL2.inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [VertexL2.ofFun_apply, mapVecCarreDuChamp_def,
    mul_left_comm (star (f x)) (1 / 2 : ℂ), mul_assoc (1 / 2 : ℂ),
    Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun δ _ ↦ by
    rw [mapMul_eval, star_mul, w_def, Complex.ofReal_mul]; ring

/-- Intertwining of discrete gradients: `V (∂ f) = ∇ f` in `MappingL2 M`. -/
@[simp, grind =] theorem edgeToMap_grad (M : MappingRepresentation G) (f : VertexL2 G) :
    M.edgeToMap (G.grad f) = M.mapGrad f := by
  refine MappingL2.ext fun ⟨⟨x, δ⟩, hc⟩ ↦ ?_
  rw [edgeToMap_apply, mapGrad_apply, dirGrad_apply]
  by_cases hxx : δ.1 x = x
  · rw [hxx, sub_self]; exact EdgeL2.eval_of_not_pos _ (by simp [G.b_diag x])
  · exact G.grad_eval_of_pos f (M.b_pos_of_c_pos_of_ne hxx hc)

/-- Intertwining of tensor-product multiplication:
`V ((f ⊗ g) ξ) = ((x, δ) ↦ f(x) g(δ x)) · V ξ` in `MappingL2 M`. -/
@[simp, grind =] theorem edgeToMap_edgeMul_tensorFun (M : MappingRepresentation G) (f g : X → ℂ)
    (ξ : EdgeL2 G) :
    M.edgeToMap (G.edgeMul (tensorFun f g) ξ) =
      M.mapMul (fun x δ ↦ f x * g (δ.1 x)) (M.edgeToMap ξ) := by
  refine MappingL2.ext fun ⟨⟨x, δ⟩, _⟩ ↦ ?_
  rw [edgeToMap_apply, G.edgeMul_eval, tensorFun_apply, mapMul_apply, edgeToMap_apply]

/-- Intertwining of conjugate-linear involutions: `V (J ξ) = J (V ξ)` in `MappingL2 M`. -/
@[simp, grind =] theorem edgeToMap_edgeInvolution (M : MappingRepresentation G) (ξ : EdgeL2 G) :
    M.edgeToMap (G.edgeInvolution ξ) = M.mapInvolution (M.edgeToMap ξ) := by
  refine MappingL2.ext fun ⟨⟨x, δ⟩, hc⟩ ↦ ?_
  rw [edgeToMap_apply, G.edgeInvolution_eval, mapInvolution_apply, edgeToMap_apply,
    M.inv_apply δ x hc]

@[simp, grind =] theorem edgeToMap_adjoint_mapInvolution (M : MappingRepresentation G)
    (η : MappingL2 M) :
    M.edgeToMap.adjoint (M.mapInvolution η) = G.edgeInvolution (M.edgeToMap.adjoint η) := by
  refine ext_inner_right ℂ fun ζ ↦ ?_
  have hζ : G.edgeInvolution (G.edgeInvolution ζ) = ζ := G.edgeInvolution_involutive ζ
  rw [← hζ, LinearMap.adjoint_inner_left, M.edgeToMap_edgeInvolution,
    M.mapInvolution_antiunitary, ← LinearMap.adjoint_inner_right, G.edgeInvolution_antiunitary]

/-- Adjoint relation `vecΓ(ξ, V* η)(x) = vecΓ(V ξ, η)(x)` between edge and mapping carré du champ.
-/
theorem vecCarreDuChamp_edgeToMap_adjoint (M : MappingRepresentation G) (ξ : EdgeL2 G)
    (η : MappingL2 M) (x : X) :
    G.vecCarreDuChamp ξ (M.edgeToMap.adjoint η) x = M.mapVecCarreDuChamp (M.edgeToMap ξ) η x := by
  have hEq : VertexL2.ofFun G (G.vecCarreDuChamp ξ (M.edgeToMap.adjoint η)) =
      VertexL2.ofFun G (M.mapVecCarreDuChamp (M.edgeToMap ξ) η) := by
    refine ext_inner_left ℂ fun ρ ↦ ?_
    rw [G.inner_vecCarreDuChamp, LinearMap.adjoint_inner_right, M.edgeToMap_edgeMul_tensorFun,
      M.inner_mapVecCarreDuChamp]; simp
  exact DFunLike.congr_fun hEq x

@[simp, grind =] theorem mapVecCarreDuChamp_edgeToMap (M : MappingRepresentation G)
    (ξ η : EdgeL2 G) (x : X) :
    M.mapVecCarreDuChamp (M.edgeToMap ξ) (M.edgeToMap η) x = G.vecCarreDuChamp ξ η x := by
  rw [← M.vecCarreDuChamp_edgeToMap_adjoint, M.edgeToMap_adjoint_edgeToMap]

@[simp, grind =] theorem mapVecCarreDuChampDiag_edgeToMap (M : MappingRepresentation G)
    (ξ : EdgeL2 G) (x : X) :
    M.mapVecCarreDuChampDiag (M.edgeToMap ξ) x = G.vecCarreDuChampDiag ξ x := by
  rw [← Complex.ofReal_inj, M.ofReal_mapVecCarreDuChampDiag, G.ofReal_vecCarreDuChampDiag,
    M.mapVecCarreDuChamp_edgeToMap]

/-- Factorization `L = ∑_{δ ∈ Γ} ∇_δ* ∇_δ` of the graph Laplacian via directional gradients. -/
theorem laplacian_eq_sum_dirGradOp_adjoint_comp (M : MappingRepresentation G) :
    G.laplacian = ∑ δ : M.maps, (M.dirGradOp δ).adjoint.comp (M.dirGradOp δ) := by
  refine LinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [LinearMap.sum_apply, inner_sum]
  have horth : ∀ {δ γ : M.maps}, δ ≠ γ → ⟪M.dirGradOp δ f, M.dirGradOp γ g⟫_ℂ = 0 := by
    intro δ γ hne; rw [MappingL2.inner_eq]
    have h0 : (∑ x : X, ∑ α : M.maps, star ((M.dirGradOp δ f).eval x α) *
        (M.dirGradOp γ g).eval x α * (M.w x α : ℂ)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun α _ ↦ by
        by_cases hα : α = δ
        · subst hα; rw [M.dirGradOp_eval_of_ne hne g x]; simp
        · rw [M.dirGradOp_eval_of_ne hα f x]; simp
    rw [h0, mul_zero]
  have hsum : (∑ δ : M.maps, ⟪f, ((M.dirGradOp δ).adjoint.comp (M.dirGradOp δ)) g⟫_ℂ) =
      ⟪M.mapGrad f, M.mapGrad g⟫_ℂ := by
    rw [← M.sum_dirGradOp_eq_mapGrad, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single δ (fun γ _ hγ ↦ horth hγ.symm)
      (fun habs ↦ absurd (Finset.mem_univ δ) habs),
      LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [hsum, ← M.edgeToMap_grad f, ← M.edgeToMap_grad g, M.inner_edgeToMap,
    G.inner_grad_eq_inner_laplacian]

theorem inner_grad_edgeMul_eq_sum_dirGradOp (M : MappingRepresentation G) (Λ : ℝ → ℝ → ℝ)
    (g : VertexL2 G) (ρ : X → ℝ) :
    ⟪G.grad g, G.edgeMul (fun e ↦ (Λ (ρ e.1) (ρ e.2) : ℂ)) (G.grad g)⟫_ℂ =
      ∑ δ : M.maps, ⟪M.dirGradOp δ g,
        M.mapMul (fun x _ ↦ (Λ (ρ x) (ρ (δ.1 x)) : ℂ)) (M.dirGradOp δ g)⟫_ℂ := by
  have hlhs : ⟪G.grad g, G.edgeMul (fun e ↦ (Λ (ρ e.1) (ρ e.2) : ℂ)) (G.grad g)⟫_ℂ =
      ⟪M.mapGrad g, M.mapMul (fun x δ ↦ (Λ (ρ x) (ρ (δ.1 x)) : ℂ)) (M.mapGrad g)⟫_ℂ := by
    rw [← M.inner_edgeToMap, M.edgeToMap_grad]; congr 1
    refine MappingL2.ext fun ⟨⟨x, δ⟩, _⟩ ↦ ?_
    rw [M.edgeToMap_apply, G.edgeMul_eval, M.mapMul_apply, ← M.edgeToMap_apply, M.edgeToMap_grad]
  rw [hlhs, ← M.sum_dirGradOp_eq_mapGrad, LinearMap.sum_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single δ
    (fun γ _ hγ ↦ by
      rw [MappingL2.inner_eq]
      have h0 : (∑ x : X, ∑ α : M.maps, star ((M.dirGradOp δ g).eval x α) *
          (M.mapMul (fun x δ ↦ (Λ (ρ x) (ρ (δ.1 x)) : ℂ)) (M.dirGradOp γ g)).eval x α *
            (M.w x α : ℂ)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun α _ ↦ by
          by_cases hα : α = δ
          · subst hα; rw [M.mapMul_eval, M.dirGradOp_eval_of_ne hγ.symm g x]; simp
          · rw [M.dirGradOp_eval_of_ne hα g x]; simp
      rw [h0, mul_zero])
    (fun habs ↦ absurd (Finset.mem_univ δ) habs)]
  congr 1; refine MappingL2.ext fun ⟨⟨x, α⟩, hc⟩ ↦ ?_
  by_cases hα : α = δ
  · subst hα; simp [mapMul_apply]
  · have h0 : M.dirGradOp δ g ⟨(x, α), hc⟩ = 0 := by
      rw [← MappingL2.eval_of_pos _ hc]; exact M.dirGradOp_eval_of_ne hα g x
    simp [mapMul_apply, h0]

/-- Reformulation of the gradient estimate `GE_Λ(K, ∞)` in terms of directional gradients `∇_δ`. -/
theorem satisfiesGradEst_iff_dirGradOp (M : MappingRepresentation G) (Λ : ℝ → ℝ → ℝ) (K : ℝ) :
    G.SatisfiesGradEst Λ K ↔
      ∀ (f : VertexL2 G) (ρ : X → ℝ), (∀ x, 0 ≤ ρ x) → ∀ t : ℝ, 0 ≤ t →
        ∑ δ : M.maps,
          (⟪M.dirGradOp δ (G.heatSemigroup t f),
            M.mapMul (fun x _ ↦ (Λ (ρ x) (ρ (δ.1 x)) : ℂ))
              (M.dirGradOp δ (G.heatSemigroup t f))⟫_ℂ).re ≤
          Real.exp (-2 * K * t) * ∑ δ : M.maps,
            (⟪M.dirGradOp δ f,
              M.mapMul (fun x _ ↦ (Λ (G.heatSemigroupReal t ρ x)
                (G.heatSemigroupReal t ρ (δ.1 x)) : ℂ)) (M.dirGradOp δ f)⟫_ℂ).re := by
  simp_rw [G.satisfiesGradEst_iff, M.inner_grad_edgeMul_eq_sum_dirGradOp, Complex.re_sum]

end MappingRepresentation

end MappingRepTheory

end WeightedGraphCurvature

end Papers.arxiv_2401_05179
