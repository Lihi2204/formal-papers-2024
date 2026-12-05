module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matin Macktoobian, Zhan Shu, Qing Zhao,
   "Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks", arXiv:2404.03066 (v1),
   https://arxiv.org/abs/2404.03066 (DOI: 10.1109/ACCESS.2024.3383436). Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03066.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Traffic Divergence Theory: Spatial and Temporal TD Dynamics

Formalizes spatial and temporal Traffic Divergence (TD) dynamics, local neighbor-coupling chain
rules, Cauchy–Schwarz and uniform-rate temporal traffic bounds, and connected positive uniformly
bounded link-flow counterexamples on `SimpleGraph V` under standard Lean axioms.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2404.03066v1`):
- Section 2.3, Definition 4: `spatialDeriv`, `spatialInvDeriv`,
  `deriv_eq_spatialInvDeriv`.
- Section 2.3, Theorem 5 & Appendix D:
  `spatialDeriv_id_add`, `spatialTD_dynamics`, `linkTD_spatialTD_dynamics`,
  `exists_linkFlow_realizing_nodeTD`, `appendix_d_erratum_counterexample`.
- Section 2.3, Example 4 & Definition 6: `exampleFour_spatialTD_dynamics`, `spatialTDRate`.
- Section 2.4, Definition 7 & Example 5: `temporalTDRate`,
  `temporalTDRate_exampleFive`.
- Section 2.4, Theorem 8 & Appendix E:
  `nodeTD_hasDerivAt_of_coupling`, `nodeTD_deriv_of_coupling`, `nodeTD_temporal_cauchy_schwarz`,
  `sum_sq_eq_inv_card_mul_sq_sum_add_variance`, `sum_sq_ge_inv_card_mul_sq_sum`,
  `nodeTD_temporal_rate_uniform_spatial`, `nodeTD_temporal_rate_uniform_temporal`, `pathFiveGraph`,
  `exists_posLinkFlow_realizing_pathFive_coupling`, `thm_nttr_counterexample_nonuniform`,
  `thm_nttr_counterexample_neg`.

## Formalization Notes

1. Section 2.3, Theorem 5 & Appendix D: for $n \ge 2$,
   differentiating $s \mapsto s + h(s)$ $n$ times yields $h^{(n)}(s)$ rather than $1 + h^{(n)}(s)$
   (`appendix_d_erratum_counterexample`), which cancels symmetrically in `spatialTD_dynamics`.
2. Section 2.4, Theorem 8 & Appendix E: replacing
   $\sum_{z \in \mathscr{N}_u} x_z^2$ by $n^{-1}(\sum_{z \in \mathscr{N}_u} x_z)^2$ drops the
   variance sum (`sum_sq_eq_inv_card_mul_sq_sum_add_variance`), and omitting $|\cdot|$ requires
   $0 \le \square_u \boxplus_u$; both failures are witnessed at $t = 1 > 0$ by strictly positive,
   uniformly bounded smooth link flows (`thm_nttr_counterexample_nonuniform`,
   `thm_nttr_counterexample_neg`).
-/

public section

namespace Papers.arxiv_2404_03066

open SimpleGraph
open scoped Topology Papers.arxiv_2404_03066

section SpatialTDDynamics

/-- The `n`-th order spatial TD derivative of a coupling function `h : ℝ → ℝ` at `x`. -/
noncomputable def spatialDeriv (h : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := iteratedDeriv n h x

/-- Definitional expansion of `spatialDeriv`. -/
theorem spatialDeriv_def (h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    spatialDeriv h n x = iteratedDeriv n h x := by rfl

/-- Zeroth-order spatial TD derivative evaluates `h` directly. -/
@[simp] theorem spatialDeriv_zero (h : ℝ → ℝ) (x : ℝ) : spatialDeriv h 0 x = h x := by
  rw [spatialDeriv_def, iteratedDeriv_zero]

/-- First-order spatial TD derivative coincides with the ordinary derivative `deriv h`. -/
@[simp] theorem spatialDeriv_one (h : ℝ → ℝ) (x : ℝ) : spatialDeriv h 1 x = deriv h x := by
  rw [spatialDeriv_def, iteratedDeriv_one]

/-- Singular local-inverse fallback `(deriv h y)⁻¹` for the spatial TD derivative of a local
inverse of `h` at `h y`. -/
noncomputable def spatialInvDeriv (h : ℝ → ℝ) (y : ℝ) : ℝ := (deriv h y)⁻¹

/-- Definitional expansion of `spatialInvDeriv`. -/
theorem spatialInvDeriv_def (h : ℝ → ℝ) (y : ℝ) :
    spatialInvDeriv h y = (deriv h y)⁻¹ := by rfl

/-- When `g` is continuous at `x` and locally a right inverse to `h` near `x`, with `h` having
nonzero derivative `d` at `g x`, the derivative of `g` at `x` equals `spatialInvDeriv h (g x)`. -/
theorem deriv_eq_spatialInvDeriv {h g : ℝ → ℝ} {d x : ℝ}
    (hg : ContinuousAt g x) (hh : HasDerivAt h d (g x)) (hd : d ≠ 0)
    (hinv : ∀ᶠ s in 𝓝 x, h (g s) = s) :
    deriv g x = spatialInvDeriv h (g x) := by
  rw [spatialInvDeriv_def, hh.deriv, (HasDerivAt.of_local_left_inverse hg hh hd hinv).deriv]

/-- For `0 < n` and `h` `C^n` at `x`, differentiating `s ↦ s + h s` adds `1` when `n = 1` and
`0` when `n ≥ 2`. -/
theorem spatialDeriv_id_add {h : ℝ → ℝ} {n : ℕ} {x : ℝ} (hn : 0 < n) (hh : ContDiffAt ℝ n h x) :
    spatialDeriv (fun s ↦ s + h s) n x = (if n = 1 then 1 else 0) + spatialDeriv h n x := by
  have hid : ContDiffAt ℝ n (id : ℝ → ℝ) x := contDiffAt_id
  rw [spatialDeriv_def, spatialDeriv_def, show (fun s : ℝ ↦ s + h s) = id + h from rfl,
    iteratedDeriv_add hid hh, iteratedDeriv_id, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne']

/-- For `0 < n` and `h` `C^n` at `x`, differentiating `s ↦ h s + s` adds `1` when `n = 1` and
`0` when `n ≥ 2`. -/
theorem spatialDeriv_add_id {h : ℝ → ℝ} {n : ℕ} {x : ℝ} (hn : 0 < n) (hh : ContDiffAt ℝ n h x) :
    spatialDeriv (fun s ↦ h s + s) n x = spatialDeriv h n x + (if n = 1 then 1 else 0) := by
  have hid : ContDiffAt ℝ n (id : ℝ → ℝ) x := contDiffAt_id
  rw [spatialDeriv_def, spatialDeriv_def, show (fun s : ℝ ↦ h s + s) = h + id from rfl,
    iteratedDeriv_add hh hid, iteratedDeriv_id, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne']

/-- For `n ≥ 2` and `h` `C^n` at `x`, `spatialDeriv (fun s ↦ s + h s) n x = spatialDeriv h n x`. -/
theorem spatialDeriv_id_add_of_two_le {h : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hn : 2 ≤ n) (hh : ContDiffAt ℝ n h x) :
    spatialDeriv (fun s ↦ s + h s) n x = spatialDeriv h n x := by
  rw [spatialDeriv_id_add (by omega) hh, ite_eq_right_iff.mpr fun h1 ↦ by omega, zero_add]

/-- Spatial TD dynamics identity: for any `n ≥ 1` and `C^n` coupling functions `hvu`, `huv`, the
difference of the `n`-th derivatives of `s ↦ s + hvu s` and `s ↦ huv s + s` equals
`spatialDeriv hvu n x - spatialDeriv huv n y`. -/
theorem spatialTD_dynamics {hvu huv : ℝ → ℝ} {n : ℕ} {x y : ℝ}
    (hn : 0 < n) (hhvu : ContDiffAt ℝ n hvu x) (hhuv : ContDiffAt ℝ n huv y) :
    spatialDeriv (fun s ↦ s + hvu s) n x - spatialDeriv (fun s ↦ huv s + s) n y =
      spatialDeriv hvu n x - spatialDeriv huv n y := by
  rw [spatialDeriv_id_add hn hhvu, spatialDeriv_add_id hn hhuv]; ring

/-- Link-flow formulation of the spatial TD dynamics identity: for adjacent vertices `u` and `v`
and parameterized link flows `Fu`, `Fv` realizing `(s, hvu s)` and `(huv s, s)` as node TDs at
`(u, v)`, the `n`-th spatial link-node TD derivative difference equals
`spatialDeriv hvu n x - spatialDeriv huv n y`. -/
theorem linkTD_spatialTD_dynamics {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    {Fu Fv : ℝ → V → V → ℝ} {hvu huv : ℝ → ℝ} {n : ℕ} {x y : ℝ}
    (hn : 0 < n) (hFu : ∀ s, IsLinkFlow G (Fu s)) (hFv : ∀ s, IsLinkFlow G (Fv s))
    (hFu_u : ∀ s, nodeTD G (Fu s) u = s) (hFu_v : ∀ s, nodeTD G (Fu s) v = hvu s)
    (hFv_v : ∀ s, nodeTD G (Fv s) v = s) (hFv_u : ∀ s, nodeTD G (Fv s) u = huv s)
    (hhvu : ContDiffAt ℝ n hvu x) (hhuv : ContDiffAt ℝ n huv y) :
    spatialDeriv (fun s ↦ linkTD (Fu s) u v) n x -
      spatialDeriv (fun s ↦ linkTD (Fv s) u v) n y =
        spatialDeriv hvu n x - spatialDeriv huv n y := by
  have hlink_u : (fun s ↦ linkTD (Fu s) u v) = fun s ↦ s + hvu s :=
    funext fun s ↦ by rw [linkTD_eq_nodeTD_add (hFu s) hadj, hFu_u s, hFu_v s]
  have hlink_v : (fun s ↦ linkTD (Fv s) u v) = fun s ↦ huv s + s :=
    funext fun s ↦ by rw [linkTD_eq_nodeTD_add (hFv s) hadj, hFv_u s, hFv_v s]
  rw [hlink_u, hlink_v]
  exact spatialTD_dynamics hn hhvu hhuv

/-- Four-vertex path graph `2 - 0 - 1 - 3` on `Fin 4`. -/
def pathFourGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization for `pathFourGraph`. -/
theorem pathFourGraph_adj (a b : Fin 4) :
    pathFourGraph.Adj a b ↔ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 1) ∨
      (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by exact Iff.rfl

/-- Decidable adjacency instance for `pathFourGraph`. -/
scoped instance instDecidableRelPathFourGraphAdj : DecidableRel pathFourGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (pathFourGraph_adj a b).symm

/-- Link flow on `pathFourGraph` sending `a` along `(2, 0)` and `b` along `(3, 1)`. -/
def pathFourFlow (a b : ℝ) (x y : Fin 4) : ℝ :=
  match x.val, y.val with | 2, 0 => a | 3, 1 => b | _, _ => 0

/-- `pathFourFlow a b` is a valid link flow on `pathFourGraph` for all `a, b : ℝ`. -/
theorem isLinkFlow_pathFourFlow (a b : ℝ) : IsLinkFlow pathFourGraph (pathFourFlow a b) := by
  rw [isLinkFlow_iff]; intro x y hxy; rw [pathFourGraph_adj] at hxy
  fin_cases x <;> fin_cases y <;> simp_all [pathFourFlow]

/-- Node TD of `pathFourFlow a b` at vertex `0` equals `a`. -/
theorem nodeTD_pathFourFlow_zero (a b : ℝ) : nodeTD pathFourGraph (pathFourFlow a b) 0 = a := by
  rw [(isLinkFlow_pathFourFlow a b).nodeTD_eq_univ_sum, Fin.sum_univ_four]
  simp only [pathFourFlow]; norm_num

/-- Node TD of `pathFourFlow a b` at vertex `1` equals `b`. -/
theorem nodeTD_pathFourFlow_one (a b : ℝ) : nodeTD pathFourGraph (pathFourFlow a b) 1 = b := by
  rw [(isLinkFlow_pathFourFlow a b).nodeTD_eq_univ_sum, Fin.sum_univ_four]
  simp only [pathFourFlow]; norm_num

/-- Link-flow realization on the four-vertex path `2 - 0 - 1 - 3`: arbitrary functions
`hvu`, `huv : ℝ → ℝ` are realized as node TD values along parameterized `IsLinkFlow` curves on
`pathFourGraph`. -/
theorem exists_linkFlow_realizing_nodeTD (hvu huv : ℝ → ℝ) :
    ∃ Fu Fv : ℝ → Fin 4 → Fin 4 → ℝ, pathFourGraph.Adj 0 1 ∧
      (∀ s, IsLinkFlow pathFourGraph (Fu s)) ∧ (∀ s, IsLinkFlow pathFourGraph (Fv s)) ∧
      (∀ s, nodeTD pathFourGraph (Fu s) 0 = s) ∧ (∀ s, nodeTD pathFourGraph (Fu s) 1 = hvu s) ∧
      (∀ s, nodeTD pathFourGraph (Fv s) 1 = s) ∧ (∀ s, nodeTD pathFourGraph (Fv s) 0 = huv s) :=
  ⟨fun s ↦ pathFourFlow s (hvu s), fun s ↦ pathFourFlow (huv s) s, by simp [pathFourGraph_adj],
    fun s ↦ isLinkFlow_pathFourFlow s (hvu s), fun s ↦ isLinkFlow_pathFourFlow (huv s) s,
    fun s ↦ nodeTD_pathFourFlow_zero s (hvu s), fun s ↦ nodeTD_pathFourFlow_one s (hvu s),
    fun s ↦ nodeTD_pathFourFlow_one (huv s) s, fun s ↦ nodeTD_pathFourFlow_zero (huv s) s⟩

/-- Counterexample refuting the higher-order (`n ≥ 2`) intermediate claim that
`spatialDeriv (fun s ↦ s + hvu s) n x = 1 + spatialDeriv hvu n x`: for `n = 2` and `hvu s = s ^ 2`
at `x = 0`, the left-hand side equals `spatialDeriv hvu 2 0`. -/
theorem appendix_d_erratum_counterexample :
    spatialDeriv (fun s ↦ s + s ^ 2) 2 0 ≠ 1 + spatialDeriv (fun s ↦ s ^ 2) 2 0 := by
  have hsq : ContDiffAt ℝ (2 : ℕ) (fun s : ℝ ↦ s ^ 2) 0 := contDiffAt_id.pow 2
  rw [spatialDeriv_id_add_of_two_le (le_refl 2) hsq]; linarith

/-- Affine spatio-temporal coupling verification: for `huv y = (m * y + b) * gt` and
`hvu x = (x / gt - b) / m` with `m ≠ 0` and `gt ≠ 0`, `hvu` and `huv` are mutual inverses and
satisfy the spatial TD dynamics identity for every `n ≥ 1`. -/
theorem exampleFour_spatialTD_dynamics {m b gt : ℝ} (hm : m ≠ 0) (hgt : gt ≠ 0) :
    let huv : ℝ → ℝ := fun y ↦ (m * y + b) * gt
    let hvu : ℝ → ℝ := fun x ↦ (x / gt - b) / m
    (∀ y, hvu (huv y) = y) ∧ (∀ x, huv (hvu x) = x) ∧ ∀ {n : ℕ}, 0 < n → ∀ x y,
      spatialDeriv (fun s ↦ s + hvu s) n x - spatialDeriv (fun s ↦ huv s + s) n y =
        spatialDeriv hvu n x - spatialDeriv huv n y := by
  intro huv hvu
  refine ⟨fun y ↦ by dsimp [hvu, huv]; field_simp; ring,
    fun x ↦ by dsimp [hvu, huv]; field_simp; ring, fun hn x y ↦ spatialTD_dynamics hn ?_ ?_⟩
  · exact (((contDiffAt_id.div_const gt).sub contDiffAt_const).div_const m)
  · exact (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).mul contDiffAt_const)

end SpatialTDDynamics

section SpatialTemporalRates

/-- The *spatial TD rate* of node `u` in `G` with respect to spatial sensitivity `dSpatial`. -/
def spatialTDRate {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dSpatial : V → V → ℝ) (u : V) : ℝ := ∑ z ∈ G.neighborFinset u, dSpatial u z

/-- Definitional expansion of `spatialTDRate`. -/
theorem spatialTDRate_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dSpatial : V → V → ℝ) (u : V) :
    spatialTDRate G dSpatial u = ∑ z ∈ G.neighborFinset u, dSpatial u z := by rfl

/-- The *temporal TD rate* of node `u` in `G` at time `t` along flow `f`. -/
noncomputable def temporalTDRate {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → V → V → ℝ) (t : ℝ) (u : V) : ℝ :=
  ∑ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t

/-- Definitional expansion of `temporalTDRate`. -/
theorem temporalTDRate_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → V → V → ℝ) (t : ℝ) (u : V) :
    temporalTDRate G f t u = ∑ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t := by rfl

/-- Chain rule for local neighbor coupling: if `nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z)`
for all `s`, `Φ` depends only on `G.neighborFinset u`, `HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z)`,
and each neighbor `z` has `HasDerivAt (fun s ↦ nodeTD G (f s) z) (dTime z) t`, then
`fun s ↦ nodeTD G (f s) u` has derivative `∑ z ∈ G.neighborFinset u, D (Pi.single z 1) * dTime z`
at `t`. -/
theorem nodeTD_hasDerivAt_of_coupling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dTime : V → ℝ) (u : V) (t : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hd : ∀ z ∈ G.neighborFinset u, HasDerivAt (fun s ↦ nodeTD G (f s) z) (dTime z) t) :
    HasDerivAt (fun s ↦ nodeTD G (f s) u)
      (∑ z ∈ G.neighborFinset u, D (Pi.single z 1) * dTime z) t := by
  let γ : ℝ → V → ℝ := fun s z ↦
    if z ∈ G.neighborFinset u then nodeTD G (f s) z else nodeTD G (f t) z
  let γ' : V → ℝ := fun z ↦ if z ∈ G.neighborFinset u then dTime z else 0
  have hγ : HasDerivAt γ γ' t := hasDerivAt_pi.mpr fun z ↦ by
    by_cases hz : z ∈ G.neighborFinset u
    · rw [show (fun s ↦ γ s z) = fun s ↦ nodeTD G (f s) z from
          funext fun s ↦ ite_eq_left_iff.mpr fun h ↦ (h hz).elim,
        show γ' z = dTime z from ite_eq_left_iff.mpr fun h ↦ (h hz).elim]; exact hd z hz
    · rw [show (fun s ↦ γ s z) = fun _ ↦ nodeTD G (f t) z from
          funext fun s ↦ ite_eq_right_iff.mpr fun h ↦ (hz h).elim,
        show γ' z = 0 from ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
      exact hasDerivAt_const t (nodeTD G (f t) z)
  rw [show (fun z ↦ nodeTD G (f t) z) = γ t from funext fun z ↦ by dsimp [γ]; split_ifs <;> rfl]
    at hΦ
  have hcomp : HasDerivAt (Φ ∘ γ) (D γ') t := hΦ.comp_hasDerivAt t hγ
  have hfun : Φ ∘ γ = fun s ↦ nodeTD G (f s) u := funext fun s ↦ (hcouple s).symm ▸
    hlocal (γ s) _ fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  have hγ'_eq : γ' = ∑ z ∈ G.neighborFinset u, dTime z • Pi.single z (1 : ℝ) := funext fun w ↦ by
    rw [Finset.sum_apply]; by_cases hw : w ∈ G.neighborFinset u
    · rw [Finset.sum_eq_single w (fun z _ hzw ↦ by simp [hzw.symm]) fun hw' ↦ (hw' hw).elim]
      dsimp [γ']; rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim]; simp
    · rw [Finset.sum_eq_zero fun z hz ↦ by simp [show w ≠ z from fun h ↦ hw (h ▸ hz)]]
      exact ite_eq_right_iff.mpr fun h ↦ (hw h).elim
  have hderiv_eq : D γ' = ∑ z ∈ G.neighborFinset u, D (Pi.single z 1) * dTime z := by
    rw [hγ'_eq, map_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hfun, hderiv_eq] at hcomp; exact hcomp

/-- Derivative form of the local-coupling chain rule for `nodeTD`. -/
theorem nodeTD_deriv_of_coupling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dTime : V → ℝ) (u : V) (t : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hd : ∀ z ∈ G.neighborFinset u, HasDerivAt (fun s ↦ nodeTD G (f s) z) (dTime z) t) :
    deriv (fun s ↦ nodeTD G (f s) u) t =
      ∑ z ∈ G.neighborFinset u, D (Pi.single z 1) * dTime z :=
  (nodeTD_hasDerivAt_of_coupling G f Φ D dTime u t hcouple hlocal hΦ hd).deriv

/-- Evaluation of `temporalTDRate` when each neighbor's TD scales linearly in `g s` with
constant neighbor-accumulated weights `∑ y ∈ G.neighborFinset z, (m * c y + b)`. -/
theorem temporalTDRate_exampleFive {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (c : V → ℝ) (g : ℝ → ℝ)
    (m b t : ℝ) (u : V) (hg : DifferentiableAt ℝ g t)
    (hdiv : ∀ z ∈ G.neighborFinset u, ∀ s,
      nodeTD G (f s) z = (∑ y ∈ G.neighborFinset z, (m * c y + b)) * g s) :
    temporalTDRate G f t u =
      deriv g t * ∑ z ∈ G.neighborFinset u, ∑ y ∈ G.neighborFinset z, (m * c y + b) := by
  rw [temporalTDRate_def]
  have hterm : ∀ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t =
      (∑ y ∈ G.neighborFinset z, (m * c y + b)) * deriv g t := fun z hz ↦ by
    rw [show (fun s ↦ nodeTD G (f s) z) = fun s ↦ (∑ y ∈ G.neighborFinset z, (m * c y + b)) * g s
      from funext (hdiv z hz)]
    exact (hg.hasDerivAt.const_mul _).deriv
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_comm]

end SpatialTemporalRates

section NodeTemporalRateBounds

private lemma nodeTD_deriv_eq_sum_dSpatial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dSpatial : V → V → ℝ) (u : V) (t : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t) :
    deriv (fun s ↦ nodeTD G (f s) u) t =
      ∑ z ∈ G.neighborFinset u, dSpatial u z * deriv (fun s ↦ nodeTD G (f s) z) t := by
  rw [nodeTD_deriv_of_coupling G f Φ D _ u t hcouple hlocal hΦ
    fun z hz ↦ (hdTime z hz).hasDerivAt]
  exact Finset.sum_congr rfl fun z hz ↦ by rw [hdSpatial z hz]

/-- Exact Cauchy–Schwarz bound for the squared node temporal traffic rate under local neighbor
coupling. -/
theorem nodeTD_temporal_cauchy_schwarz {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dSpatial : V → V → ℝ) (u : V) (t : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t) :
    (deriv (fun s ↦ nodeTD G (f s) u) t) ^ 2 ≤
      (∑ z ∈ G.neighborFinset u, dSpatial u z ^ 2) *
        (∑ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t ^ 2) := by
  rw [nodeTD_deriv_eq_sum_dSpatial G f Φ D dSpatial u t hcouple hlocal hΦ hdSpatial hdTime]
  exact Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset u)
    (fun z ↦ dSpatial u z) (fun z ↦ deriv (fun s ↦ nodeTD G (f s) z) t)

/-- Variance identity on a nonempty finset: the sum of squares decomposes into
`(s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2` plus the sum of squared deviations from the mean. -/
theorem sum_sq_eq_inv_card_mul_sq_sum_add_variance {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (a : ι → ℝ) :
    ∑ i ∈ s, a i ^ 2 = (s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2 +
      ∑ i ∈ s, (a i - (s.card : ℝ)⁻¹ * ∑ j ∈ s, a j) ^ 2 := by
  set n : ℝ := (s.card : ℝ); set S : ℝ := ∑ i ∈ s, a i
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [Finset.sum_congr rfl (fun i _ ↦ show (a i - n⁻¹ * S) ^ 2 =
      a i ^ 2 - 2 * (n⁻¹ * S) * a i + (n⁻¹ * S) ^ 2 by ring),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  change ∑ i ∈ s, a i ^ 2 =
    n⁻¹ * S ^ 2 + (∑ i ∈ s, a i ^ 2 - 2 * (n⁻¹ * S) * S + n * (n⁻¹ * S) ^ 2)
  field_simp [hn_ne]; ring

/-- Inequality direction of the variance identity: `(s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2` is at
most `∑ i ∈ s, a i ^ 2`. -/
theorem sum_sq_ge_inv_card_mul_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2 ≤ ∑ i ∈ s, a i ^ 2 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · have hcs : (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := sq_sum_le_card_mul_sum_sq
    have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs).card_pos
    calc (s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2
        ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2) := by gcongr
      _ = ∑ i ∈ s, a i ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Equality `(s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2 = ∑ i ∈ s, a i ^ 2` on a nonempty finset
holds if and only if all terms `a i` (`i ∈ s`) equal the mean. -/
theorem sum_sq_eq_inv_card_mul_sq_sum_iff {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (a : ι → ℝ) :
    (s.card : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2 = ∑ i ∈ s, a i ^ 2 ↔
      ∀ i ∈ s, a i = (s.card : ℝ)⁻¹ * ∑ j ∈ s, a j := by
  rw [sum_sq_eq_inv_card_mul_sq_sum_add_variance s hs a]
  constructor
  · intro h i hi
    have hsum : ∑ j ∈ s, (a j - (s.card : ℝ)⁻¹ * ∑ k ∈ s, a k) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i hi))
  · intro h
    have hzero : ∑ i ∈ s, (a i - (s.card : ℝ)⁻¹ * ∑ j ∈ s, a j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, sub_self, sq, zero_mul]
    linarith

private lemma sum_mul_eq_inv_card_of_const_left {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (c : ℝ) (ha : ∀ z ∈ s, a z = c) :
    ∑ z ∈ s, a z * b z = (s.card : ℝ)⁻¹ * ((∑ z ∈ s, a z) * ∑ z ∈ s, b z) := by
  have hl : ∑ z ∈ s, a z * b z = c * ∑ z ∈ s, b z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z hz ↦ by rw [ha z hz]
  have ha_sum : ∑ z ∈ s, a z = (s.card : ℝ) * c := by
    rw [Finset.sum_congr rfl ha, Finset.sum_const, nsmul_eq_mul]
  rw [hl, ha_sum]
  by_cases hcard : s.card = 0
  · simp [Finset.card_eq_zero.mp hcard]
  · have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard; field_simp [hne]

/-- Absolute-value temporal rate bound when all neighbors `z ∈ G.neighborFinset u` share a uniform
spatial sensitivity `dSpatial u z = c`. -/
theorem nodeTD_temporal_rate_uniform_spatial_abs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dSpatial : V → V → ℝ) (u : V) (t c : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t)
    (huniform : ∀ z ∈ G.neighborFinset u, dSpatial u z = c) :
    |deriv (fun s ↦ nodeTD G (f s) u) t| ≤
      ((G.neighborFinset u).card : ℝ)⁻¹ *
        |spatialTDRate G dSpatial u * temporalTDRate G f t u| := by
  rw [nodeTD_deriv_eq_sum_dSpatial G f Φ D dSpatial u t hcouple hlocal hΦ hdSpatial hdTime,
    sum_mul_eq_inv_card_of_const_left (G.neighborFinset u) (dSpatial u) _ c huniform,
    ← spatialTDRate_def, ← temporalTDRate_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Two-sided temporal traffic rate bound under uniform spatial sensitivities
`dSpatial u z = c` and nonnegativity `0 ≤ spatialTDRate G dSpatial u * temporalTDRate G f t u`. -/
theorem nodeTD_temporal_rate_uniform_spatial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dSpatial : V → V → ℝ) (u : V) (t c : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t)
    (huniform : ∀ z ∈ G.neighborFinset u, dSpatial u z = c)
    (hnonneg : 0 ≤ spatialTDRate G dSpatial u * temporalTDRate G f t u) :
    -((G.neighborFinset u).card : ℝ)⁻¹ * (spatialTDRate G dSpatial u * temporalTDRate G f t u) ≤
      deriv (fun s ↦ nodeTD G (f s) u) t ∧ deriv (fun s ↦ nodeTD G (f s) u) t ≤
      ((G.neighborFinset u).card : ℝ)⁻¹ *
        (spatialTDRate G dSpatial u * temporalTDRate G f t u) := by
  have habs := nodeTD_temporal_rate_uniform_spatial_abs G f Φ D dSpatial u t c
    hcouple hlocal hΦ hdSpatial hdTime huniform
  rw [abs_of_nonneg hnonneg, abs_le] at habs; simpa [neg_mul] using habs

/-- Absolute-value temporal rate bound when all neighbors `z ∈ G.neighborFinset u` share a uniform
temporal derivative `deriv (fun s ↦ nodeTD G (f s) z) t = c`. -/
theorem nodeTD_temporal_rate_uniform_temporal_abs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dSpatial : V → V → ℝ) (u : V) (t c : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t)
    (huniform : ∀ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t = c) :
    |deriv (fun s ↦ nodeTD G (f s) u) t| ≤
      ((G.neighborFinset u).card : ℝ)⁻¹ *
        |spatialTDRate G dSpatial u * temporalTDRate G f t u| := by
  have hcomm : (∑ z ∈ G.neighborFinset u, dSpatial u z * deriv (fun s ↦ nodeTD G (f s) z) t) =
      ∑ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t * dSpatial u z :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [nodeTD_deriv_eq_sum_dSpatial G f Φ D dSpatial u t hcouple hlocal hΦ hdSpatial hdTime, hcomm,
    sum_mul_eq_inv_card_of_const_left (G.neighborFinset u) _ (dSpatial u) c huniform,
    mul_comm (∑ z ∈ G.neighborFinset u, _), ← spatialTDRate_def, ← temporalTDRate_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Two-sided temporal traffic rate bound under uniform neighbor temporal rates
`deriv (fun s ↦ nodeTD G (f s) z) t = c` and nonnegativity
`0 ≤ spatialTDRate G dSpatial u * temporalTDRate G f t u`. -/
theorem nodeTD_temporal_rate_uniform_temporal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → V → V → ℝ) (Φ : (V → ℝ) → ℝ)
    (D : (V → ℝ) →L[ℝ] ℝ) (dSpatial : V → V → ℝ) (u : V) (t c : ℝ)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : V → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t)
    (huniform : ∀ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t = c)
    (hnonneg : 0 ≤ spatialTDRate G dSpatial u * temporalTDRate G f t u) :
    -((G.neighborFinset u).card : ℝ)⁻¹ * (spatialTDRate G dSpatial u * temporalTDRate G f t u) ≤
      deriv (fun s ↦ nodeTD G (f s) u) t ∧ deriv (fun s ↦ nodeTD G (f s) u) t ≤
      ((G.neighborFinset u).card : ℝ)⁻¹ *
        (spatialTDRate G dSpatial u * temporalTDRate G f t u) := by
  have habs := nodeTD_temporal_rate_uniform_temporal_abs G f Φ D dSpatial u t c
    hcouple hlocal hΦ hdSpatial hdTime huniform
  rw [abs_of_nonneg hnonneg, abs_le] at habs; simpa [neg_mul] using habs

private lemma hasDerivAt_sin_sub_one : HasDerivAt (fun s : ℝ ↦ Real.sin (s - 1)) 1 1 := by
  simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).sin

/-- Five-vertex path graph `3 - 1 - 0 - 2 - 4` on `Fin 5` in which vertex `0` has neighbor set
`{1, 2}` and external leaf neighbors `3` and `4` allow the divergences at `1` and `2` to vary
independently. -/
def pathFiveGraph : SimpleGraph (Fin 5) where
  Adj a b := (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization for `pathFiveGraph`. -/
theorem pathFiveGraph_adj (a b : Fin 5) :
    pathFiveGraph.Adj a b ↔ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨
      (a = 4 ∧ b = 2) := by exact Iff.rfl

/-- Decidable adjacency instance for `pathFiveGraph`. -/
scoped instance instDecidableRelPathFiveGraphAdj : DecidableRel pathFiveGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (pathFiveGraph_adj a b).symm

/-- `pathFiveGraph` is a connected five-vertex network. -/
theorem pathFiveGraph_connected : pathFiveGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun w ↦ ?_⟩
  have h01 : pathFiveGraph.Adj 0 1 := by simp [pathFiveGraph_adj]
  have h02 : pathFiveGraph.Adj 0 2 := by simp [pathFiveGraph_adj]
  fin_cases w <;> [exact Reachable.refl 0; exact h01.reachable; exact h02.reachable;
    exact h01.reachable.trans (by simp [pathFiveGraph_adj] : pathFiveGraph.Adj 1 3).reachable;
    exact h02.reachable.trans (by simp [pathFiveGraph_adj] : pathFiveGraph.Adj 2 4).reachable]

private lemma pathFiveGraph_neighborFinset_zero :
    pathFiveGraph.neighborFinset 0 = ({1, 2} : Finset (Fin 5)) := by
  ext z; rw [mem_neighborFinset, pathFiveGraph_adj]; fin_cases z <;> simp

private def pathFiveCoupledFlow (B u₁ u₂ : ℝ) (a b : Fin 5) : ℝ :=
  match a.val, b.val with
  | 0, 1 => B + u₂ - 2 * u₁ | 1, 0 => B | 0, 2 => B | 2, 0 => B
  | 1, 3 => B + u₂ - 3 * u₁ | 3, 1 => B | 4, 2 => B + u₂ | 2, 4 => B | _, _ => 0

private lemma isLinkFlow_pathFiveCoupledFlow (B u₁ u₂ : ℝ) :
    IsLinkFlow pathFiveGraph (pathFiveCoupledFlow B u₁ u₂) := by
  rw [isLinkFlow_iff]; intro a b hab; rw [pathFiveGraph_adj] at hab
  fin_cases a <;> fin_cases b <;> simp_all [pathFiveCoupledFlow]

private lemma nodeTD_pathFiveCoupledFlow (B u₁ u₂ : ℝ) :
    nodeTD pathFiveGraph (pathFiveCoupledFlow B u₁ u₂) 0 = 2 * u₁ - u₂ ∧
    nodeTD pathFiveGraph (pathFiveCoupledFlow B u₁ u₂) 1 = u₁ ∧
    nodeTD pathFiveGraph (pathFiveCoupledFlow B u₁ u₂) 2 = u₂ := by
  have hf := isLinkFlow_pathFiveCoupledFlow B u₁ u₂
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [hf.nodeTD_eq_univ_sum, Fin.sum_univ_five]; simp [pathFiveCoupledFlow]) <;> ring

/-- Any bounded two-dimensional pair of neighbor trajectories `u₁, u₂ : ℝ → ℝ` at vertices `1`
and `2` of `pathFiveGraph` is realized by a strictly positive, uniformly bounded link flow whose
divergence at `0` satisfies `2 * u₁ - u₂` at all times. -/
theorem exists_posLinkFlow_realizing_pathFive_coupling {u₁ u₂ : ℝ → ℝ} {K : ℝ}
    (hu₁ : ∀ s, |u₁ s| ≤ K) (hu₂ : ∀ s, |u₂ s| ≤ K) :
    ∃ f : ℝ → Fin 5 → Fin 5 → ℝ, (∀ s, IsPosLinkFlow pathFiveGraph (f s)) ∧
      IsUniformlyBoundedFlow pathFiveGraph f ∧ (∀ s, nodeTD pathFiveGraph (f s) 1 = u₁ s) ∧
      (∀ s, nodeTD pathFiveGraph (f s) 2 = u₂ s) ∧ ∀ s, nodeTD pathFiveGraph (f s) 0 =
        2 * nodeTD pathFiveGraph (f s) 1 - nodeTD pathFiveGraph (f s) 2 := by
  set M : ℝ := max K 0; have hM : 0 ≤ M := le_max_right K 0; have hK : K ≤ M := le_max_left K 0
  let f : ℝ → Fin 5 → Fin 5 → ℝ := fun s ↦ pathFiveCoupledFlow (4 * M + 1) (u₁ s) (u₂ s)
  have hb₁ (s : ℝ) : -M ≤ u₁ s ∧ u₁ s ≤ M :=
    ⟨by linarith [(abs_le.mp (hu₁ s)).1], by linarith [(abs_le.mp (hu₁ s)).2]⟩
  have hb₂ (s : ℝ) : -M ≤ u₂ s ∧ u₂ s ≤ M :=
    ⟨by linarith [(abs_le.mp (hu₂ s)).1], by linarith [(abs_le.mp (hu₂ s)).2]⟩
  have hpos (s : ℝ) : IsPosLinkFlow pathFiveGraph (f s) := isPosLinkFlow_iff.mpr
    ⟨isLinkFlow_pathFiveCoupledFlow _ _ _, fun a b hab ↦ by
      rw [pathFiveGraph_adj] at hab; fin_cases a <;> fin_cases b <;>
        simp_all [f, pathFiveCoupledFlow] <;> linarith [(hb₁ s).2, (hb₂ s).1]⟩
  refine ⟨f, hpos, isUniformlyBoundedFlow_iff.mpr ⟨fun s ↦ (hpos s).isLinkFlow, 8 * M + 1,
    fun s a b ↦ by
      rw [abs_le]; refine ⟨?_, ?_⟩ <;> fin_cases a <;> fin_cases b <;>
        simp [f, pathFiveCoupledFlow] <;>
        linarith [hM, (hb₁ s).1, (hb₁ s).2, (hb₂ s).1, (hb₂ s).2]⟩,
    fun s ↦ (nodeTD_pathFiveCoupledFlow _ _ _).2.1, fun s ↦ (nodeTD_pathFiveCoupledFlow _ _ _).2.2,
    fun s ↦ by rw [(nodeTD_pathFiveCoupledFlow _ _ _).1, (nodeTD_pathFiveCoupledFlow _ _ _).2.1,
      (nodeTD_pathFiveCoupledFlow _ _ _).2.2]⟩

/-- Nonuniform counterexample on the connected path `pathFiveGraph` (`Fin 5`) at positive time
`t = 1`: a strictly positive, uniformly bounded smooth link flow realizes the two-dimensionally
identifiable neighbor coupling `Φ x = 2 * x 1 - x 2` (`dSpatial 0 1 = 2`, `dSpatial 0 2 = -1`)
with `0 < spatialTDRate * temporalTDRate`, yet violates both the unrestricted two-sided temporal
rate inequality and its absolute-value relaxation. -/
theorem thm_nttr_counterexample_nonuniform :
    pathFiveGraph.Connected ∧ ∃ (f : ℝ → Fin 5 → Fin 5 → ℝ) (Φ : (Fin 5 → ℝ) → ℝ)
      (D : (Fin 5 → ℝ) →L[ℝ] ℝ) (dSpatial : Fin 5 → Fin 5 → ℝ),
      let t : ℝ := 1
      0 < t ∧ (∀ s, IsPosLinkFlow pathFiveGraph (f s)) ∧ IsUniformlyBoundedFlow pathFiveGraph f ∧
      (∀ s, nodeTD pathFiveGraph (f s) 0 = Φ (fun z ↦ nodeTD pathFiveGraph (f s) z)) ∧
      (∀ a b : Fin 5 → ℝ, (∀ z ∈ pathFiveGraph.neighborFinset 0, a z = b z) → Φ a = Φ b) ∧
      HasFDerivAt Φ D (fun z ↦ nodeTD pathFiveGraph (f t) z) ∧
      (∀ z ∈ pathFiveGraph.neighborFinset 0, dSpatial 0 z = D (Pi.single z 1)) ∧
      dSpatial 0 1 = 2 ∧ dSpatial 0 2 = -1 ∧
      (∀ z ∈ pathFiveGraph.neighborFinset 0,
        DifferentiableAt ℝ (fun s ↦ nodeTD pathFiveGraph (f s) z) t) ∧
      0 < spatialTDRate pathFiveGraph dSpatial 0 * temporalTDRate pathFiveGraph f t 0 ∧
      ¬ (-(((pathFiveGraph.neighborFinset 0).card : ℝ)⁻¹ *
          (spatialTDRate pathFiveGraph dSpatial 0 * temporalTDRate pathFiveGraph f t 0)) ≤
          deriv (fun s ↦ nodeTD pathFiveGraph (f s) 0) t ∧
        deriv (fun s ↦ nodeTD pathFiveGraph (f s) 0) t ≤
          ((pathFiveGraph.neighborFinset 0).card : ℝ)⁻¹ *
          (spatialTDRate pathFiveGraph dSpatial 0 * temporalTDRate pathFiveGraph f t 0)) ∧
      ¬ (|deriv (fun s ↦ nodeTD pathFiveGraph (f s) 0) t| ≤
          ((pathFiveGraph.neighborFinset 0).card : ℝ)⁻¹ *
          |spatialTDRate pathFiveGraph dSpatial 0 * temporalTDRate pathFiveGraph f t 0|) := by
  let δ : ℝ → ℝ := fun s ↦ Real.sin (s - 1)
  obtain ⟨f, hpos, hbnd, hn1', hn2', hcouple'⟩ :=
    exists_posLinkFlow_realizing_pathFive_coupling (u₁ := fun s ↦ -1 * δ s) (u₂ := fun s ↦ 2 * δ s)
      (K := 2) (fun s ↦ by rw [abs_mul]; norm_num; linarith [Real.abs_sin_le_one (s - 1)])
      (fun s ↦ by rw [abs_mul]; norm_num; linarith [Real.abs_sin_le_one (s - 1)])
  let D : (Fin 5 → ℝ) →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj 1 - ContinuousLinearMap.proj 2
  let dSpatial : Fin 5 → Fin 5 → ℝ := fun _ z ↦ D (Pi.single z 1)
  have hnb0 := pathFiveGraph_neighborFinset_zero
  have hn1 : (fun s ↦ nodeTD pathFiveGraph (f s) 1) = fun s ↦ -1 * δ s := funext hn1'
  have hn2 : (fun s ↦ nodeTD pathFiveGraph (f s) 2) = fun s ↦ 2 * δ s := funext hn2'
  have hn0 : (fun s ↦ nodeTD pathFiveGraph (f s) 0) = fun s ↦ -4 * δ s :=
    funext fun s ↦ by rw [hcouple' s, hn1' s, hn2' s]; ring
  have hd1 : dSpatial 0 1 = 2 := by simp [dSpatial, D, Pi.single_apply]
  have hd2 : dSpatial 0 2 = -1 := by simp [dSpatial, D, Pi.single_apply]
  have hsp : spatialTDRate pathFiveGraph dSpatial 0 = 1 := by
    rw [spatialTDRate_def, hnb0, Finset.sum_pair (by decide), hd1, hd2]; norm_num
  have htm : temporalTDRate pathFiveGraph f 1 0 = 1 := by
    rw [temporalTDRate_def, hnb0, Finset.sum_pair (by decide), hn1, hn2,
      (hasDerivAt_sin_sub_one.const_mul (-1 : ℝ)).deriv,
      (hasDerivAt_sin_sub_one.const_mul (2 : ℝ)).deriv]; norm_num
  have hd0 : deriv (fun s ↦ nodeTD pathFiveGraph (f s) 0) 1 = -4 := by
    rw [hn0, (hasDerivAt_sin_sub_one.const_mul (-4 : ℝ)).deriv]; norm_num
  have hcard : ((pathFiveGraph.neighborFinset 0).card : ℝ) = 2 := by
    rw [hnb0, Finset.card_pair (by decide)]; norm_num
  refine ⟨pathFiveGraph_connected, f, D, D, dSpatial, one_pos, hpos, hbnd, hcouple', fun a b hab ↦
    by change 2 * a 1 - a 2 = 2 * b 1 - b 2
       rw [hab 1 (by rw [hnb0]; decide), hab 2 (by rw [hnb0]; decide)],
    D.hasFDerivAt, fun _ _ ↦ rfl, hd1, hd2, ?_, by rw [hsp, htm]; norm_num,
    by rw [hcard, hsp, htm, hd0]; norm_num, by rw [hcard, hsp, htm, hd0]; norm_num⟩
  intro z hz; rw [hnb0, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [hn1]; exact (hasDerivAt_sin_sub_one.const_mul (-1 : ℝ)).differentiableAt
  · rw [hn2]; exact (hasDerivAt_sin_sub_one.const_mul (2 : ℝ)).differentiableAt

private lemma exampleOneGraph_connected : exampleOneGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun w ↦ ?_⟩
  fin_cases w <;> [exact Reachable.refl 0;
    exact (by simp [exampleOneGraph_adj] : exampleOneGraph.Adj 0 1).reachable;
    exact (by simp [exampleOneGraph_adj] : exampleOneGraph.Adj 0 2).reachable]

private lemma exampleOneGraph_neighborFinset_zero :
    exampleOneGraph.neighborFinset 0 = ({1, 2} : Finset (Fin 3)) := by
  ext z; rw [mem_neighborFinset, exampleOneGraph_adj]; fin_cases z <;> simp

private def posStarSymFlow (d : ℝ) (a b : Fin 3) : ℝ :=
  match a.val, b.val with
  | 0, 1 => 10 + d | 1, 0 => 10 | 0, 2 => 10 + d | 2, 0 => 10 | _, _ => 0

private lemma isLinkFlow_posStarSymFlow (d : ℝ) :
    IsLinkFlow exampleOneGraph (posStarSymFlow d) := by
  rw [isLinkFlow_iff]; intro a b hab; rw [exampleOneGraph_adj] at hab
  fin_cases a <;> fin_cases b <;> simp_all [posStarSymFlow]

private lemma nodeTD_posStarSymFlow (d : ℝ) :
    nodeTD exampleOneGraph (posStarSymFlow d) 0 = -2 * d ∧
    nodeTD exampleOneGraph (posStarSymFlow d) 1 = d ∧
    nodeTD exampleOneGraph (posStarSymFlow d) 2 = d := by
  have hf := isLinkFlow_posStarSymFlow d
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [hf.nodeTD_eq_univ_sum, Fin.sum_univ_three]; simp [posStarSymFlow]); ring

private lemma exampleOneGraph_nodeTD_neg_sum (g : Fin 3 → Fin 3 → ℝ)
    (hg : IsLinkFlow exampleOneGraph g) :
    nodeTD exampleOneGraph g 0 = -(nodeTD exampleOneGraph g 1 + nodeTD exampleOneGraph g 2) := by
  have h0 (u v : Fin 3) (h : ¬ exampleOneGraph.Adj u v) := hg.eq_zero_of_not_adj h
  rw [hg.nodeTD_eq_univ_sum 0, hg.nodeTD_eq_univ_sum 1, hg.nodeTD_eq_univ_sum 2,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    h0 1 2 (by simp [exampleOneGraph_adj]), h0 2 1 (by simp [exampleOneGraph_adj]),
    h0 0 0 (by simp), h0 1 1 (by simp), h0 2 2 (by simp)]; ring

/-- Negative-product counterexample on the connected star `exampleOneGraph` (`Fin 3`) at positive
time `t = 1`: even for a strictly positive, uniformly bounded smooth link flow with uniform spatial
sensitivities `-1` and a global linear coupling valid for all link flows on `exampleOneGraph`, the
two-sided temporal rate inequality fails whenever `spatialTDRate * temporalTDRate < 0`. -/
theorem thm_nttr_counterexample_neg :
    exampleOneGraph.Connected ∧ ∃ (f : ℝ → Fin 3 → Fin 3 → ℝ) (Φ : (Fin 3 → ℝ) → ℝ)
      (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (dSpatial : Fin 3 → Fin 3 → ℝ),
      let t : ℝ := 1
      0 < t ∧ (∀ s, IsPosLinkFlow exampleOneGraph (f s)) ∧
      IsUniformlyBoundedFlow exampleOneGraph f ∧
      (∀ g, IsLinkFlow exampleOneGraph g →
        nodeTD exampleOneGraph g 0 = Φ (fun z ↦ nodeTD exampleOneGraph g z)) ∧
      (∀ a b : Fin 3 → ℝ, (∀ z ∈ exampleOneGraph.neighborFinset 0, a z = b z) → Φ a = Φ b) ∧
      HasFDerivAt Φ D (fun z ↦ nodeTD exampleOneGraph (f t) z) ∧
      (∀ z ∈ exampleOneGraph.neighborFinset 0, dSpatial 0 z = D (Pi.single z 1)) ∧
      (∀ z ∈ exampleOneGraph.neighborFinset 0, dSpatial 0 z = -1) ∧
      (∀ z ∈ exampleOneGraph.neighborFinset 0,
        DifferentiableAt ℝ (fun s ↦ nodeTD exampleOneGraph (f s) z) t) ∧
      spatialTDRate exampleOneGraph dSpatial 0 * temporalTDRate exampleOneGraph f t 0 < 0 ∧
      ¬ (-(((exampleOneGraph.neighborFinset 0).card : ℝ)⁻¹ *
          (spatialTDRate exampleOneGraph dSpatial 0 * temporalTDRate exampleOneGraph f t 0)) ≤
          deriv (fun s ↦ nodeTD exampleOneGraph (f s) 0) t ∧
        deriv (fun s ↦ nodeTD exampleOneGraph (f s) 0) t ≤
          ((exampleOneGraph.neighborFinset 0).card : ℝ)⁻¹ *
          (spatialTDRate exampleOneGraph dSpatial 0 * temporalTDRate exampleOneGraph f t 0)) := by
  let δ : ℝ → ℝ := fun s ↦ Real.sin (s - 1)
  let f : ℝ → Fin 3 → Fin 3 → ℝ := fun s ↦ posStarSymFlow (δ s)
  let D : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
  let dSpatial : Fin 3 → Fin 3 → ℝ := fun _ z ↦ D (Pi.single z 1)
  have hnb0 := exampleOneGraph_neighborFinset_zero
  have hδ (s : ℝ) : -1 ≤ δ s ∧ δ s ≤ 1 := abs_le.mp (Real.abs_sin_le_one (s - 1))
  have hpos (s : ℝ) : IsPosLinkFlow exampleOneGraph (f s) := isPosLinkFlow_iff.mpr
    ⟨isLinkFlow_posStarSymFlow (δ s), fun a b hab ↦ by
      rw [exampleOneGraph_adj] at hab; fin_cases a <;> fin_cases b <;>
        simp_all [f, posStarSymFlow] <;> linarith [(hδ s).1]⟩
  have hbnd : IsUniformlyBoundedFlow exampleOneGraph f := isUniformlyBoundedFlow_iff.mpr
    ⟨fun s ↦ (hpos s).isLinkFlow, 11, fun s a b ↦ by
      rw [abs_le]; refine ⟨?_, ?_⟩ <;> fin_cases a <;> fin_cases b <;>
        simp [f, posStarSymFlow] <;> linarith [(hδ s).1, (hδ s).2]⟩
  have hn0 : (fun s ↦ nodeTD exampleOneGraph (f s) 0) = fun s ↦ -2 * δ s :=
    funext fun s ↦ (nodeTD_posStarSymFlow (δ s)).1
  have hn1 : (fun s ↦ nodeTD exampleOneGraph (f s) 1) = δ :=
    funext fun s ↦ (nodeTD_posStarSymFlow (δ s)).2.1
  have hn2 : (fun s ↦ nodeTD exampleOneGraph (f s) 2) = δ :=
    funext fun s ↦ (nodeTD_posStarSymFlow (δ s)).2.2
  have hd_unif (z : Fin 3) (hz : z ∈ exampleOneGraph.neighborFinset 0) : dSpatial 0 z = -1 := by
    rw [hnb0, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [dSpatial, D, Pi.single_apply]
  have hsp : spatialTDRate exampleOneGraph dSpatial 0 = -2 := by
    rw [spatialTDRate_def, hnb0, Finset.sum_pair (by decide),
      hd_unif 1 (by rw [hnb0]; decide), hd_unif 2 (by rw [hnb0]; decide)]; norm_num
  have htm : temporalTDRate exampleOneGraph f 1 0 = 2 := by
    rw [temporalTDRate_def, hnb0, Finset.sum_pair (by decide), hn1, hn2,
      hasDerivAt_sin_sub_one.deriv]; norm_num
  have hd0 : deriv (fun s ↦ nodeTD exampleOneGraph (f s) 0) 1 = -2 := by
    rw [hn0, (hasDerivAt_sin_sub_one.const_mul (-2 : ℝ)).deriv]; norm_num
  have hcard : ((exampleOneGraph.neighborFinset 0).card : ℝ) = 2 := by
    rw [hnb0, Finset.card_pair (by decide)]; norm_num
  refine ⟨exampleOneGraph_connected, f, D, D, dSpatial, one_pos, hpos, hbnd, fun g hg ↦ ?_,
    fun a b hab ↦ ?_, D.hasFDerivAt, fun _ _ ↦ rfl, hd_unif, ?_, by rw [hsp, htm]; norm_num,
    by rw [hcard, hsp, htm, hd0]; norm_num⟩
  · dsimp only [D]; simp only [FunLike.coe_neg, FunLike.coe_add, Pi.neg_apply, Pi.add_apply,
      ContinuousLinearMap.proj_apply]; exact exampleOneGraph_nodeTD_neg_sum g hg
  · change -(a 1 + a 2) = -(b 1 + b 2)
    rw [hab 1 (by rw [hnb0]; decide), hab 2 (by rw [hnb0]; decide)]
  · intro z hz; rw [hnb0, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [rw [hn1]; rw [hn2]] <;>
      exact hasDerivAt_sin_sub_one.differentiableAt

end NodeTemporalRateBounds

end Papers.arxiv_2404_03066
