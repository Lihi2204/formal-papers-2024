module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.ThreeOne

/-!
# Space-Time Algebra $C\ell_{3,1}$

This module defines the 16-dimensional space-time Clifford algebra $C\ell_{3,1}$ over $\mathbb{R}$
on the canonical carrier `CliffordAlgebra (TauCeti.realCliffordForm 3 1)`, its 16 basis elements,
grade projections $\langle h \rangle_k$, principal reverse $\widetilde{h}$, scalar trace
$\mathrm{Tr}(h) = h_0$, and Euclidean Hilbert space structure
$|h|^2 = \mathrm{Tr}(h \widetilde{h})$.

## Main definitions

* `Papers.arxiv_2405_10990.STA`: the space-time algebra
  `CliffordAlgebra (TauCeti.realCliffordForm 3 1)`.
* `Papers.arxiv_2405_10990.e₁`, `e₂`, `e₃`, `eₜ`: the orthonormal basis generators of
  $\mathbb{R}^{3,1}$, with $e_1^2 = e_2^2 = e_3^2 = 1$ and $e_t^2 = -1$.
* `Papers.arxiv_2405_10990.i₃`, `iₛₜ`: the spatial 3-pseudoscalar $e_1 e_2 e_3$ and
  space-time 4-pseudoscalar $e_t i_3$, both squaring to $-1$.
* `Papers.arxiv_2405_10990.staBasis` and `gradePart`: the 16-element orthogonal-product basis
  and degree-$k$ projections $\langle h \rangle_k$.
* `Papers.arxiv_2405_10990.principalReverse`: the principal reverse $\widetilde{h}$.
* `Papers.arxiv_2405_10990.staTrace`, `staInner`, `staNormSq`, `staNorm`: scalar trace,
  Euclidean inner product, and multivector norm.
* Basis product definitions (`e₁₂_def`, `e₁₃_def`, `e₂₃_def`, `eₜ₁_def`, `eₜ₂_def`, `eₜ₃_def`,
  `i₃_def`, `eₜ₁₂_def`, `eₜ₁₃_def`, `eₜ₂₃_def`, `iₛₜ_def`) and anticommutation rules
  (`e₁_mul_eₜ`, `e₂_mul_eₜ`, `e₃_mul_eₜ`, `e₂_mul_e₁`, `e₃_mul_e₁`, `e₃_mul_e₂`, `i₃_mul_eₜ`).

## Source correspondence

* Section 2.1: equations (`\ref{eq2}`), (`\ref{eq1}`) (with
  $\epsilon_j = +1$ for spatial indices $j \in \{1, 2, 3\}$ and $\epsilon_t = -1$, correcting
  the typographical $\epsilon_j = -1$ on line 179), (`\ref{eq3}`), (`\ref{eq9}`), (`\ref{eq10}`),
  (`\ref{eq11}`), and (`\ref{eq12}`) of `arXiv:2405.10990v1`.
-/

public section

namespace Papers.arxiv_2405_10990

open CliffordAlgebra TauCeti

/-- The space-time Clifford algebra $C\ell_{3,1}$ over $\mathbb{R}$, with spatial generators
$e_1, e_2, e_3$ squaring to $+1$ and timelike generator $e_t$ squaring to $-1$. -/
abbrev STA : Type := CliffordAlgebra (realCliffordForm 3 1)

/-- Canonical embedding of $\mathbb{R}^{3,1}$ into `STA`. -/
noncomputable def staVec (v : Fin 4 → ℝ) : STA := ι (realCliffordForm 3 1) v

/-- First spatial unit vector $e_1 \in C\ell_{3,1}$. -/
noncomputable def e₁ : STA := staVec (Pi.single 0 1)

/-- Second spatial unit vector $e_2 \in C\ell_{3,1}$. -/
noncomputable def e₂ : STA := staVec (Pi.single 1 1)

/-- Third spatial unit vector $e_3 \in C\ell_{3,1}$. -/
noncomputable def e₃ : STA := staVec (Pi.single 2 1)

/-- Timelike unit vector $e_t \in C\ell_{3,1}$. -/
noncomputable def eₜ : STA := staVec (Pi.single 3 1)

/-- Spatial bivector $e_{12} = e_1 e_2$. -/
noncomputable def e₁₂ : STA := e₁ * e₂

theorem e₁₂_def : e₁₂ = e₁ * e₂ := by rfl

/-- Spatial bivector $e_{13} = e_1 e_3$. -/
noncomputable def e₁₃ : STA := e₁ * e₃

theorem e₁₃_def : e₁₃ = e₁ * e₃ := by rfl

/-- Spatial bivector $e_{23} = e_2 e_3$. -/
noncomputable def e₂₃ : STA := e₂ * e₃

theorem e₂₃_def : e₂₃ = e₂ * e₃ := by rfl

/-- Space-time bivector $e_{t1} = e_t e_1$. -/
noncomputable def eₜ₁ : STA := eₜ * e₁

theorem eₜ₁_def : eₜ₁ = eₜ * e₁ := by rfl

/-- Space-time bivector $e_{t2} = e_t e_2$. -/
noncomputable def eₜ₂ : STA := eₜ * e₂

theorem eₜ₂_def : eₜ₂ = eₜ * e₂ := by rfl

/-- Space-time bivector $e_{t3} = e_t e_3$. -/
noncomputable def eₜ₃ : STA := eₜ * e₃

theorem eₜ₃_def : eₜ₃ = eₜ * e₃ := by rfl

/-- Spatial unit volume 3-vector $i_3 = e_1 e_2 e_3$. -/
noncomputable def i₃ : STA := e₁ * e₂ * e₃

theorem i₃_def : i₃ = e₁ * e₂ * e₃ := by rfl

/-- Space-time trivector $e_{t12} = e_t e_1 e_2$. -/
noncomputable def eₜ₁₂ : STA := eₜ * e₁₂

theorem eₜ₁₂_def : eₜ₁₂ = eₜ * e₁₂ := by rfl

/-- Space-time trivector $e_{t13} = e_t e_1 e_3$. -/
noncomputable def eₜ₁₃ : STA := eₜ * e₁₃

theorem eₜ₁₃_def : eₜ₁₃ = eₜ * e₁₃ := by rfl

/-- Space-time trivector $e_{t23} = e_t e_2 e_3$. -/
noncomputable def eₜ₂₃ : STA := eₜ * e₂₃

theorem eₜ₂₃_def : eₜ₂₃ = eₜ * e₂₃ := by rfl

/-- Space-time unit pseudoscalar $i_{st} = e_t i_3$. -/
noncomputable def iₛₜ : STA := eₜ * i₃

theorem iₛₜ_def : iₛₜ = eₜ * i₃ := by rfl

/-! ### Fundamental generator multiplication rules -/

private theorem staVec_sq (i : Fin 4) :
    staVec (Pi.single i 1) * staVec (Pi.single i 1) =
      algebraMap ℝ STA (realCliffordWeight 3 1 i) := by
  rw [staVec, ι_sq_scalar, realCliffordForm_apply_single, one_pow, mul_one]

private theorem staVec_anticomm {i j : Fin 4} (hij : i ≠ j) :
    staVec (Pi.single i 1) * staVec (Pi.single j 1) =
      -(staVec (Pi.single j 1) * staVec (Pi.single i 1)) := by
  have h := ι_mul_ι_add_swap (Q := realCliffordForm 3 1) (Pi.single i 1) (Pi.single j 1)
  have hortho := isOrtho_realCliffordForm_single (p := 3) (q := 1) hij 1 1
  rw [QuadraticMap.polar, hortho] at h
  simp only [add_sub_cancel_left, sub_self, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem e₁_mul_e₁ : e₁ * e₁ = 1 := by
  rw [e₁, staVec_sq, realCliffordWeight_of_lt (by decide), map_one]

@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = 1 := by
  rw [e₂, staVec_sq, realCliffordWeight_of_lt (by decide), map_one]

@[simp]
theorem e₃_mul_e₃ : e₃ * e₃ = 1 := by
  rw [e₃, staVec_sq, realCliffordWeight_of_lt (by decide), map_one]

@[simp]
theorem eₜ_mul_eₜ : eₜ * eₜ = -1 := by
  rw [eₜ, staVec_sq, realCliffordWeight_of_le (by decide), map_neg, map_one]

theorem e₁_mul_e₂ : e₁ * e₂ = -(e₂ * e₁) := staVec_anticomm (by decide)
theorem e₁_mul_e₃ : e₁ * e₃ = -(e₃ * e₁) := staVec_anticomm (by decide)
theorem e₂_mul_e₃ : e₂ * e₃ = -(e₃ * e₂) := staVec_anticomm (by decide)
theorem eₜ_mul_e₁ : eₜ * e₁ = -(e₁ * eₜ) := staVec_anticomm (by decide)
theorem eₜ_mul_e₂ : eₜ * e₂ = -(e₂ * eₜ) := staVec_anticomm (by decide)
theorem eₜ_mul_e₃ : eₜ * e₃ = -(e₃ * eₜ) := staVec_anticomm (by decide)

theorem e₁_mul_eₜ : e₁ * eₜ = -(eₜ * e₁) := by rw [eₜ_mul_e₁, neg_neg]
theorem e₂_mul_eₜ : e₂ * eₜ = -(eₜ * e₂) := by rw [eₜ_mul_e₂, neg_neg]
theorem e₃_mul_eₜ : e₃ * eₜ = -(eₜ * e₃) := by rw [eₜ_mul_e₃, neg_neg]
theorem e₂_mul_e₁ : e₂ * e₁ = -(e₁ * e₂) := by rw [e₁_mul_e₂, neg_neg]
theorem e₃_mul_e₁ : e₃ * e₁ = -(e₁ * e₃) := by rw [e₁_mul_e₃, neg_neg]
theorem e₃_mul_e₂ : e₃ * e₂ = -(e₂ * e₃) := by rw [e₂_mul_e₃, neg_neg]

/-- The spatial 3-pseudoscalar satisfies $i_3^2 = -1$. -/
@[simp]
theorem i₃_mul_i₃ : i₃ * i₃ = -1 := by
  calc i₃ * i₃ = e₁ * e₂ * (e₃ * e₁) * e₂ * e₃ := by simp [i₃, mul_assoc]
    _ = - (e₁ * (e₂ * e₁) * e₃ * e₂ * e₃) := by rw [e₃_mul_e₁]; noncomm_ring
    _ = (e₁ * e₁) * (e₂ * e₃) * e₂ * e₃ := by rw [e₂_mul_e₁]; noncomm_ring
    _ = e₂ * (e₃ * e₂) * e₃ := by rw [e₁_mul_e₁]; noncomm_ring
    _ = - ((e₂ * e₂) * (e₃ * e₃)) := by rw [e₃_mul_e₂]; noncomm_ring
    _ = -1 := by rw [e₂_mul_e₂, e₃_mul_e₃]; noncomm_ring

/-- $e_t$ and $i_3$ anticommute: $e_t i_3 = - i_3 e_t$. -/
theorem eₜ_mul_i₃ : eₜ * i₃ = -(i₃ * eₜ) := by
  calc eₜ * i₃ = (eₜ * e₁) * e₂ * e₃ := by simp [i₃, mul_assoc]
    _ = - (e₁ * (eₜ * e₂) * e₃) := by rw [eₜ_mul_e₁]; noncomm_ring
    _ = e₁ * e₂ * (eₜ * e₃) := by rw [eₜ_mul_e₂]; noncomm_ring
    _ = -(i₃ * eₜ) := by rw [eₜ_mul_e₃]; simp only [i₃]; noncomm_ring

/-- $i_3$ and $e_t$ anticommute: $i_3 e_t = - e_t i_3$. -/
theorem i₃_mul_eₜ : i₃ * eₜ = -(eₜ * i₃) := by
  simp [eₜ_mul_i₃]

/-- The space-time pseudoscalar satisfies $i_{st}^2 = -1$. -/
@[simp]
theorem iₛₜ_mul_iₛₜ : iₛₜ * iₛₜ = -1 := by
  calc iₛₜ * iₛₜ = eₜ * (i₃ * eₜ) * i₃ := by simp [iₛₜ, mul_assoc]
    _ = -((eₜ * eₜ) * (i₃ * i₃)) := by rw [i₃_mul_eₜ]; noncomm_ring
    _ = -1 := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring

/-! ### 16-element basis and grade decomposition -/

/-- The 16-element orthogonal-product basis of `STA` indexed by subsets of `Fin 4`. -/
noncomputable def staBasis : Module.Basis (Finset (Fin 4)) ℝ STA :=
  CliffordAlgebra.basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin 4))

/-- Dimension of `STA` is $16$. -/
theorem finrank_sta : Module.finrank ℝ STA = 16 := by
  simp [finrank_cliffordAlgebra_realCliffordForm 3 1]

/-- The degree-$k$ homogeneous projection $\langle h \rangle_k$ ($0 \le k \le 4$). -/
noncomputable def gradePart (k : ℕ) : STA →ₗ[ℝ] STA where
  toFun h := ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin 4) ↦ s.card = k),
    staBasis.repr h s • staBasis s
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
      ← Finset.smul_sum]

/-- Every element $h \in C\ell_{3,1}$ decomposes into its five graded parts (eq. `\ref{eq3}`). -/
theorem eq_sum_gradePart (h : STA) :
    h = gradePart 0 h + gradePart 1 h + gradePart 2 h + gradePart 3 h + gradePart 4 h := by
  have hcard : ∀ s ∈ (Finset.univ : Finset (Finset (Fin 4))), s.card ∈ Finset.range 5 := by
    intro s _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_trans (Finset.card_le_univ s) (by simp))
  have hfib : ∑ k ∈ Finset.range 5, gradePart k h = h := by
    change ∑ k ∈ Finset.range 5,
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin 4) ↦ s.card = k),
        staBasis.repr h s • staBasis s = h
    rw [Finset.sum_fiberwise_of_maps_to hcard (fun s ↦ staBasis.repr h s • staBasis s),
      staBasis.sum_repr]
  conv_lhs => rw [← hfib]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

/-! ### Principal reverse, scalar trace, and Euclidean inner product -/

private def timeReflectLin : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 0, v 1, v 2, -v 3]
  invFun v := ![v 0, v 1, v 2, -v 3]
  map_add' x y := by
    funext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by
    funext i; fin_cases i <;> simp
  left_inv x := by
    funext i; fin_cases i <;> simp
  right_inv x := by
    funext i; fin_cases i <;> simp

private def timeReflectIsometry :
    (realCliffordForm 3 1).IsometryEquiv (realCliffordForm 3 1) where
  toLinearEquiv := timeReflectLin
  map_app' v := by
    simp [realCliffordForm_three_one_apply, timeReflectLin]

private theorem timeReflectIsometry_apply (v : Fin 4 → ℝ) :
    timeReflectIsometry v = ![v 0, v 1, v 2, -v 3] := rfl

private noncomputable def timeReflectAlg : STA ≃ₐ[ℝ] STA :=
  equivOfIsometry timeReflectIsometry

private theorem timeReflectIsometry_single_spatial {i : Fin 4} (hi : i ≠ 3) :
    timeReflectIsometry (Pi.single i 1) = Pi.single i 1 := by
  fin_cases i
  · funext j; fin_cases j <;> simp [timeReflectIsometry_apply]
  · funext j; fin_cases j <;> simp [timeReflectIsometry_apply]
  · funext j; fin_cases j <;> simp [timeReflectIsometry_apply]
  · exact absurd rfl hi

private theorem timeReflectIsometry_single_three :
    timeReflectIsometry (Pi.single (3 : Fin 4) 1) = -(Pi.single (3 : Fin 4) 1) := by
  funext j; fin_cases j <;> simp [timeReflectIsometry_apply]

@[simp]
private theorem timeReflectAlg_e₁ : timeReflectAlg e₁ = e₁ := by
  have h : (0 : Fin 4) ≠ 3 := by decide
  simp [timeReflectAlg, e₁, staVec, equivOfIsometry_apply, timeReflectIsometry_single_spatial h]

@[simp]
private theorem timeReflectAlg_e₂ : timeReflectAlg e₂ = e₂ := by
  have h : (1 : Fin 4) ≠ 3 := by decide
  simp [timeReflectAlg, e₂, staVec, equivOfIsometry_apply, timeReflectIsometry_single_spatial h]

@[simp]
private theorem timeReflectAlg_e₃ : timeReflectAlg e₃ = e₃ := by
  have h : (2 : Fin 4) ≠ 3 := by decide
  simp [timeReflectAlg, e₃, staVec, equivOfIsometry_apply, timeReflectIsometry_single_spatial h]

@[simp]
private theorem timeReflectAlg_eₜ : timeReflectAlg eₜ = -eₜ := by
  simp [timeReflectAlg, eₜ, staVec, equivOfIsometry_apply, timeReflectIsometry_single_three]

@[simp]
private theorem timeReflectAlg_i₃ : timeReflectAlg i₃ = i₃ := by
  simp [i₃, map_mul]

private theorem timeReflectAlg_involutive (h : STA) :
    timeReflectAlg (timeReflectAlg h) = h := by
  induction h using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
      simp only [timeReflectAlg, equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
      congr 1
      funext j; fin_cases j <;> simp [timeReflectIsometry_apply]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- The principal reverse $\widetilde{h}$ of $h \in C\ell_{3,1}$ (eq. `\ref{eq9}`), defined by
composing Clifford reversal with time reflection $e_t \mapsto -e_t$. -/
noncomputable def principalReverse : STA →ₗ[ℝ] STA :=
  reverse.comp timeReflectAlg.toLinearMap

@[simp]
theorem principalReverse_one : principalReverse 1 = 1 := by
  simp [principalReverse]

@[simp]
theorem principalReverse_algebraMap (r : ℝ) :
    principalReverse (algebraMap ℝ STA r) = algebraMap ℝ STA r := by
  simp [principalReverse]

theorem principalReverse_add (h₁ h₂ : STA) :
    principalReverse (h₁ + h₂) = principalReverse h₁ + principalReverse h₂ :=
  map_add principalReverse h₁ h₂

/-- Principal reverse is anti-multiplicative:
$\widetilde{h_1 h_2} = \widetilde{h_2} \widetilde{h_1}$ (eq. `\ref{eq10}`). -/
@[simp]
theorem principalReverse_mul (h₁ h₂ : STA) :
    principalReverse (h₁ * h₂) = principalReverse h₂ * principalReverse h₁ := by
  simp [principalReverse, map_mul, reverse.map_mul]

/-- Principal reverse is an involution: $\widetilde{\widetilde{h}} = h$ (eq. `\ref{eq10}`). -/
@[simp]
theorem principalReverse_involutive (h : STA) :
    principalReverse (principalReverse h) = h := by
  have hcomm : ∀ x : STA, reverse (timeReflectAlg x) = timeReflectAlg (reverse x) := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r => simp
    | ι v => simp [timeReflectAlg, equivOfIsometry_apply]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul a b ha hb => simp [map_mul, reverse.map_mul, ha, hb]
  simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
    Function.comp_apply]
  rw [hcomm, reverse_reverse, timeReflectAlg_involutive]

@[simp]
theorem principalReverse_e₁ : principalReverse e₁ = e₁ := by
  simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
    Function.comp_apply, timeReflectAlg_e₁]
  simp [e₁, staVec]

@[simp]
theorem principalReverse_e₂ : principalReverse e₂ = e₂ := by
  simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
    Function.comp_apply, timeReflectAlg_e₂]
  simp [e₂, staVec]

@[simp]
theorem principalReverse_e₃ : principalReverse e₃ = e₃ := by
  simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
    Function.comp_apply, timeReflectAlg_e₃]
  simp [e₃, staVec]

@[simp]
theorem principalReverse_eₜ : principalReverse eₜ = -eₜ := by
  simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
    Function.comp_apply, timeReflectAlg_eₜ, map_neg]
  simp [eₜ, staVec]

@[simp]
theorem principalReverse_i₃ : principalReverse i₃ = -i₃ := by
  calc principalReverse i₃ = e₃ * (e₂ * e₁) := by simp [i₃, mul_assoc]
    _ = -(e₃ * e₁) * e₂ := by rw [e₂_mul_e₁]; noncomm_ring
    _ = e₁ * (e₃ * e₂) := by rw [e₃_mul_e₁]; noncomm_ring
    _ = -i₃ := by rw [e₃_mul_e₂]; simp only [i₃]; noncomm_ring

@[simp]
theorem principalReverse_iₛₜ : principalReverse iₛₜ = -iₛₜ := by
  calc principalReverse iₛₜ = principalReverse i₃ * principalReverse eₜ := by
        simp [iₛₜ]
    _ = (-i₃) * (-eₜ) := by rw [principalReverse_i₃, principalReverse_eₜ]
    _ = i₃ * eₜ := by noncomm_ring
    _ = -iₛₜ := by rw [i₃_mul_eₜ]; rfl

/-- The scalar trace $\mathrm{Tr}(h) = h_0$ on $C\ell_{3,1}$ (eq. `\ref{eq11}`). -/
noncomputable def staTrace : STA →ₗ[ℝ] ℝ :=
  scalarTrace (realCliffordForm 3 1)

@[simp]
theorem staTrace_one : staTrace 1 = 1 :=
  scalarTrace_one

@[simp]
theorem staTrace_algebraMap (r : ℝ) : staTrace (algebraMap ℝ STA r) = r :=
  scalarTrace_algebraMap r

/-- Cyclic symmetry of the scalar trace: $\mathrm{Tr}(h_1 h_2) = \mathrm{Tr}(h_2 h_1)$. -/
theorem staTrace_mul_comm (h₁ h₂ : STA) : staTrace (h₁ * h₂) = staTrace (h₂ * h₁) :=
  scalarTrace_mul_comm h₁ h₂

/-- Three-factor cyclic symmetry: $\mathrm{Tr}(h_1 h_2 h_3) = \mathrm{Tr}(h_3 h_1 h_2)$
(eq. `\ref{eq12}`). -/
theorem staTrace_mul_three (h₁ h₂ h₃ : STA) :
    staTrace (h₁ * h₂ * h₃) = staTrace (h₃ * h₁ * h₂) := by
  calc staTrace (h₁ * h₂ * h₃) = staTrace (h₃ * (h₁ * h₂)) := staTrace_mul_comm _ _
    _ = staTrace (h₃ * h₁ * h₂) := by rw [mul_assoc]

@[simp]
theorem staTrace_principalReverse (h : STA) :
    staTrace (principalReverse h) = staTrace h := by
  have htr : ∀ x : STA, staTrace (timeReflectAlg x) = staTrace x := by
    intro x
    rw [staTrace, scalarTrace_eq_of_algEquiv timeReflectAlg x]
  simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
    Function.comp_apply, staTrace, scalarTrace_reverse]
  exact htr h

/-- Euclidean inner product $\langle h_1, h_2 \rangle = \mathrm{Tr}(h_1 \widetilde{h_2})$
on `STA`. -/
noncomputable def staInner (h₁ h₂ : STA) : ℝ :=
  staTrace (h₁ * principalReverse h₂)

theorem staInner_def (h₁ h₂ : STA) : staInner h₁ h₂ = staTrace (h₁ * principalReverse h₂) := by rfl

/-- Squared Euclidean multivector norm $|h|^2 = \mathrm{Tr}(h \widetilde{h})$ on `STA`. -/
noncomputable def staNormSq (h : STA) : ℝ :=
  staInner h h

theorem staNormSq_def (h : STA) : staNormSq h = staInner h h := by rfl

private theorem staBasis_eq_prod (s : Finset (Fin 4)) :
    staBasis s = ((s.sort (· ≤ ·)).map (fun i ↦ staVec (Pi.single i 1))).prod := by
  have hortho := isOrthoᵢ_associated_realCliffordForm 3 1
  rw [staBasis, basis_eq_prod_map_sort hortho, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [staVec, Pi.basisFun_apply]

private theorem principalReverse_staBasis_mul_self (s : Finset (Fin 4)) :
    principalReverse (staBasis s) * staBasis s = 1 := by
  rw [staBasis_eq_prod]
  induction s.sort (· ≤ ·) with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, principalReverse_mul, mul_assoc]
      have hi : principalReverse (staVec (Pi.single i 1)) * staVec (Pi.single i 1) = 1 := by
        fin_cases i
        · change principalReverse e₁ * e₁ = 1; simp
        · change principalReverse e₂ * e₂ = 1; simp
        · change principalReverse e₃ * e₃ = 1; simp
        · change principalReverse eₜ * eₜ = 1; simp
      calc principalReverse (l.map fun i ↦ staVec (Pi.single i 1)).prod *
            (principalReverse (staVec (Pi.single i 1)) *
              (staVec (Pi.single i 1) * (l.map fun i ↦ staVec (Pi.single i 1)).prod))
          = principalReverse (l.map fun i ↦ staVec (Pi.single i 1)).prod *
              ((principalReverse (staVec (Pi.single i 1)) * staVec (Pi.single i 1)) *
                (l.map fun i ↦ staVec (Pi.single i 1)).prod) := by noncomm_ring
        _ = principalReverse (l.map fun i ↦ staVec (Pi.single i 1)).prod *
              (l.map fun i ↦ staVec (Pi.single i 1)).prod := by rw [hi, one_mul]
        _ = 1 := ih

private theorem timeReflectAlg_prod_staVec (l : List (Fin 4)) (hl : l.Nodup) :
    timeReflectAlg (l.map fun i ↦ staVec (Pi.single i 1)).prod =
      (if (3 : Fin 4) ∈ l then (-1 : ℝ) else 1) •
        (l.map fun i ↦ staVec (Pi.single i 1)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rcases List.nodup_cons.mp hl with ⟨hi_not_mem, hl'⟩
      simp only [List.map_cons, List.prod_cons, map_mul, List.mem_cons]
      have hi : timeReflectAlg (staVec (Pi.single i 1)) =
          (if (3 : Fin 4) = i then (-1 : ℝ) else 1) • staVec (Pi.single i 1) := by
        fin_cases i
        · change timeReflectAlg e₁ = (1 : ℝ) • e₁; rw [timeReflectAlg_e₁, one_smul]
        · change timeReflectAlg e₂ = (1 : ℝ) • e₂; rw [timeReflectAlg_e₂, one_smul]
        · change timeReflectAlg e₃ = (1 : ℝ) • e₃; rw [timeReflectAlg_e₃, one_smul]
        · change timeReflectAlg eₜ = (-1 : ℝ) • eₜ; rw [timeReflectAlg_eₜ, neg_one_smul]
      rw [hi, ih hl', smul_mul_smul_comm]
      congr 1
      by_cases h3i : (3 : Fin 4) = i
      · subst h3i
        simp [hi_not_mem]
      · simp [h3i]

private theorem staTrace_principalReverse_staBasis_mul_staBasis (s t : Finset (Fin 4)) :
    staTrace (principalReverse (staBasis s) * staBasis t) = if s = t then 1 else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, principalReverse_staBasis_mul_self, staTrace_one]
  · rw [ite_eq_right hst]
    have hortho := isOrthoᵢ_associated_realCliffordForm 3 1
    have h0 : staTrace (reverse (staBasis s) * staBasis t) = 0 := by
      have h1 := scalarTrace_reverse_basis_mul_basis hortho s t
      rw [ite_eq_right hst] at h1
      exact h1
    have htr : timeReflectAlg (staBasis s) =
        (if (3 : Fin 4) ∈ s then (-1 : ℝ) else 1) • staBasis s := by
      simpa [staBasis_eq_prod] using
        timeReflectAlg_prod_staVec (s.sort (· ≤ ·)) (s.sort_nodup (· ≤ ·))
    have hrev : principalReverse (staBasis s) =
        (if (3 : Fin 4) ∈ s then (-1 : ℝ) else 1) • reverse (staBasis s) := by
      simp only [principalReverse, LinearMap.coe_comp, AlgEquiv.toLinearMap_apply,
        Function.comp_apply, htr, map_smul]
    rw [hrev, smul_mul_assoc, map_smul, h0, smul_zero]

/-- Coordinate formula for the Euclidean inner product on `STA`:
$\mathrm{Tr}(h_1 \widetilde{h_2}) = \sum_{s \subseteq \{0,1,2,3\}} (h_1)_s (h_2)_s$. -/
theorem staInner_eq_sum_repr (h₁ h₂ : STA) :
    staInner h₁ h₂ = ∑ s : Finset (Fin 4), staBasis.repr h₁ s * staBasis.repr h₂ s := by
  rw [staInner, staTrace_mul_comm]
  conv_lhs =>
    rw [← staBasis.sum_repr h₁, ← staBasis.sum_repr h₂, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, staTrace_principalReverse_staBasis_mul_staBasis, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s (fun t _ hts ↦ ite_eq_right (Ne.symm hts))
    (fun hs ↦ absurd (Finset.mem_univ s) hs)]
  simp only [↓reduceIte]

/-- The squared norm $|h|^2 = \mathrm{Tr}(h \widetilde{h})$ is the sum of squares of the 16
basis coordinates. -/
theorem staNormSq_eq_sum_sq (h : STA) :
    staNormSq h = ∑ s : Finset (Fin 4), (staBasis.repr h s) ^ 2 := by
  simp only [staNormSq, staInner_eq_sum_repr, sq]

theorem staNormSq_nonneg (h : STA) : 0 ≤ staNormSq h := by
  rw [staNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

theorem staNormSq_eq_zero_iff (h : STA) : staNormSq h = 0 ↔ h = 0 := by
  rw [staNormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _]
  constructor
  · intro hs
    apply staBasis.repr.injective
    ext s
    rw [map_zero, Finsupp.zero_apply]
    exact sq_eq_zero_iff.mp (hs s (Finset.mem_univ s))
  · rintro rfl s _
    simp

/-- Euclidean norm $|h| = \sqrt{\mathrm{Tr}(h \widetilde{h})}$ on `STA`. -/
noncomputable def staNorm (h : STA) : ℝ :=
  Real.sqrt (staNormSq h)

theorem staNorm_def (h : STA) : staNorm h = Real.sqrt (staNormSq h) := by rfl

theorem staNorm_sq (h : STA) : staNorm h ^ 2 = staNormSq h :=
  Real.sq_sqrt (staNormSq_nonneg h)

theorem staNorm_nonneg (h : STA) : 0 ≤ staNorm h :=
  Real.sqrt_nonneg _

theorem staNorm_eq_zero_iff (h : STA) : staNorm h = 0 ↔ h = 0 := by
  rw [staNorm, Real.sqrt_eq_zero (staNormSq_nonneg h), staNormSq_eq_zero_iff]

/-- Euclidean inner-product core on `STA` induced by
$\langle x, y \rangle = \mathrm{Tr}(x \widetilde{y})$. -/
@[instance_reducible]
noncomputable def staInnerCore : InnerProductSpace.Core ℝ STA where
  inner x y := staInner x y
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [staInner_eq_sum_repr, staInner_eq_sum_repr]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  re_inner_nonneg x := staNormSq_nonneg x
  add_left x y z := by
    simp [staInner, add_mul, map_add]
  smul_left x y r := by
    simp [staInner, map_smul]
  definite x hx := (staNormSq_eq_zero_iff x).mp hx

/-- Scoped normed additive commutative group instance on `STA` from `staInnerCore`. -/
noncomputable scoped instance instNormedAddCommGroupSTA : NormedAddCommGroup STA :=
  staInnerCore.toNormedAddCommGroup

/-- Scoped real Hilbert space instance on `STA` from `staInnerCore`. -/
noncomputable scoped instance instInnerProductSpaceSTA : InnerProductSpace ℝ STA :=
  InnerProductSpace.ofCore staInnerCore.toCore

@[scoped simp]
theorem inner_eq_staInner (h₁ h₂ : STA) : @inner ℝ STA _ h₁ h₂ = staInner h₁ h₂ := by rfl

@[scoped simp]
theorem norm_eq_staNorm (h : STA) : ‖h‖ = staNorm h := by rfl

end Papers.arxiv_2405_10990
