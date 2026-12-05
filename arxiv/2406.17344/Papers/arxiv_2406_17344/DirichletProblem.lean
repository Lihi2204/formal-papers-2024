module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2406_17344.GraphEnergy
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Punctured and Renormalized Dirichlet Problems over Ordered Fields

This module formalizes the punctured Dirichlet problem, the discrete minimum/maximum principle,
Dirichlet energy minimization, domain monotonicity, and the renormalized Dirichlet problem on
finite connected subsets of weighted graphs over ordered fields:

1. **Punctured Dirichlet problem and maximum principle**:
   existence, uniqueness, strict interior positivity, upper bound `≤ 1`, energy identity, boundary
   flux identity, Pythagorean identity, Dirichlet energy minimization, and domain monotonicity for
   `IsDirichletSolution` and `dirichletSol`.
2. **Renormalized Dirichlet problem and invertibility of `Δ_K`**:
   strict positivity of `Δ v(a)` and linear equivalence `restrictLaplacianLinearEquiv` on proper
   finite subsets `Kset ≠ Set.univ`, unique solution `renormDirichletSol`, inverse positivity, and
   counterexamples on `Set.univ` (`Fin 2` over `ℝ`).

## Main declarations

- `IsDirichletSolution`, `nonneg_of_laplacian_nonneg_punctured`,
  `existsUnique_isDirichletSolution`, `dirichletSol`, `dirichletSol_isDirichletSolution`,
  `eq_dirichletSol_of_isDirichletSolution`
- `dirichletSol_pos`, `dirichletSol_le_one`, `energyForm_dirichletSol`,
  `dirichletSol_laplacian_mul_vertexWeight_eq_neg_finsum`, `energyForm_eq_add_sub_dirichletSol`,
  `energyForm_dirichletSol_le`, `dirichletSol_mono`
- `dirichletSol_laplacian_pos`, `restrictLaplacian_bijective`, `restrictLaplacianLinearEquiv`,
  `restrictLaplacianLinearEquiv_symm_nonneg`, `renormDirichletSol`,
  `existsUnique_renormDirichlet`, `dirichletSol_eq_renormDirichletSol_div`
- `fin2UnitGraph`, `isOrderedFieldGraph_fin2UnitGraph`,
  `not_bijective_restrictLaplacian_univ_fin2`, `not_exists_renormDirichlet_univ_fin2`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.1, lines 223–268):
  - `\label{dirpr}` and `\label{thm::maxpr}` (Proposition 2.3): `IsDirichletSolution`,
    `existsUnique_isDirichletSolution`, `dirichletSol`, `dirichletSol_pos`, `dirichletSol_le_one`,
    `energyForm_dirichletSol`, `dirichletSol_laplacian_mul_vertexWeight_eq_neg_finsum`,
    `energyForm_dirichletSol_le`, `dirichletSol_mono`.
  - `\label{dirprmod}` and `\label{lem:RenDP}` (Lemma 2.4): `restrictLaplacian_bijective`,
    `restrictLaplacianLinearEquiv`, `renormDirichletSol`, `existsUnique_renormDirichlet`,
    `dirichletSol_eq_renormDirichletSol_div`, `renormDirichletSol_nonneg`.

## Formalization Notes

- **Statement note on Lemma 2.4 (`\label{lem:RenDP}`, lines 260–267)**: On a finite graph when
  `K = V` (`Kset = Set.univ`), `Δ_V` annihilates constant functions, so `Δ_V` is not invertible and
  `Δ_V ṽ = 1_a` has no solution (`not_bijective_restrictLaplacian_univ_fin2` and
  `not_exists_renormDirichlet_univ_fin2` on `Fin 2` over `ℝ`). Adding the proper-subset hypothesis
  `Kset ≠ Set.univ` yields full invertibility and unique solvability.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Punctured Dirichlet problem and maximum principle -/

section DirichletDefs

variable {V K : Type*} [Field K]

/-- `v : V → K` solves the punctured Dirichlet problem on `Kset` centered at `a` if `Δ v = 0` on
`Kset \ {a}`, `v a = 1`, and `v = 0` outside `Kset`. -/
def IsDirichletSolution (b : V → V → K) (Kset : Set V) (a : V) (v : V → K) : Prop :=
  (∀ x ∈ Kset, x ≠ a → graphLaplacian b v x = 0) ∧ v a = 1 ∧ ∀ x, x ∉ Kset → v x = 0

theorem isDirichletSolution_def (b : V → V → K) (Kset : Set V) (a : V) (v : V → K) :
    IsDirichletSolution b Kset a v =
      ((∀ x ∈ Kset, x ≠ a → graphLaplacian b v x = 0) ∧ v a = 1 ∧ ∀ x, x ∉ Kset → v x = 0) := by
  rfl

theorem isDirichletSolution_iff {b : V → V → K} {Kset : Set V} {a : V} {v : V → K} :
    IsDirichletSolution b Kset a v ↔
      (∀ x ∈ Kset, x ≠ a → graphLaplacian b v x = 0) ∧ v a = 1 ∧ ∀ x, x ∉ Kset → v x = 0 := .rfl

theorem IsDirichletSolution.laplacian_eq_zero {b : V → V → K} {Kset : Set V} {a : V} {v : V → K}
    (hv : IsDirichletSolution b Kset a v) {x : V} (hx : x ∈ Kset) (hxa : x ≠ a) :
    graphLaplacian b v x = 0 := hv.1 x hx hxa

theorem IsDirichletSolution.apply_self {b : V → V → K} {Kset : Set V} {a : V} {v : V → K}
    (hv : IsDirichletSolution b Kset a v) : v a = 1 := hv.2.1

theorem IsDirichletSolution.apply_of_notMem {b : V → V → K} {Kset : Set V} {a : V} {v : V → K}
    (hv : IsDirichletSolution b Kset a v) {x : V} (hx : x ∉ Kset) : v x = 0 := hv.2.2 x hx

theorem IsDirichletSolution.hasFiniteSupport {b : V → V → K} {Kset : Set V} (hK : Kset.Finite)
    {a : V} {v : V → K} (hv : IsDirichletSolution b Kset a v) :
    (Function.support v).Finite :=
  hK.subset fun x hx ↦ by by_contra hxK; exact hx (hv.apply_of_notMem hxK)

end DirichletDefs

section DirichletProblem

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Discrete minimum principle on a finite connected subset `Kset` punctured at `a`: if `u` is
superharmonic on `Kset \ {a}` and nonnegative at `a` and outside `Kset`, then `0 ≤ u` everywhere. -/
theorem nonneg_of_laplacian_nonneg_punctured {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {u : V → K}
    (hsuper : ∀ x ∈ Kset, x ≠ a → 0 ≤ graphLaplacian b u x)
    (hua : 0 ≤ u a) (hu_out : ∀ x, x ∉ Kset → 0 ≤ u x) (x : V) :
    0 ≤ u x := by
  by_cases hxK : x ∈ Kset
  · by_contra hneg; push Not at hneg
    obtain ⟨xmin, hxmin_mem, hmin_le⟩ :=
      hK.toFinset.exists_min_image u ⟨x, hK.mem_toFinset.mpr hxK⟩
    have hxminK : xmin ∈ Kset := hK.mem_toFinset.mp hxmin_mem
    have humin_neg : u xmin < 0 := (hmin_le x (hK.mem_toFinset.mpr hxK)).trans_lt hneg
    have hle_all : ∀ y : V, u xmin ≤ u y := fun y ↦ by
      by_cases hyK : y ∈ Kset
      · exact hmin_le y (hK.mem_toFinset.mpr hyK)
      · exact humin_neg.le.trans (hu_out y hyK)
    obtain ⟨n, γ, hγ0, hγn, hpath⟩ := hconn.exists_path hxminK ha
    have hconst : ∀ k : Fin (n + 1), u (γ k) = u xmin := by
      intro k; induction k using Fin.induction with
      | zero => simp [hγ0]
      | succ i ih =>
        have hiK : γ i.castSucc ∈ Kset := hpath.mem i.castSucc
        have hia : γ i.castSucc ≠ a := fun heq ↦ by
          have hua_eq : u a = u xmin := heq ▸ ih
          linarith
        have hsum_nn : 0 ≤ ∑ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
            b (γ i.castSucc) y * (u (γ i.castSucc) - u y) := by
          rw [← vertexWeight_mul_graphLaplacian_eq_sum hb hlf]
          exact mul_nonneg (vertexWeight_nonneg hb _) (hsuper _ hiK hia)
        have hterm_nonpos : ∀ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
            b (γ i.castSucc) y * (u (γ i.castSucc) - u y) ≤ 0 := fun y _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hb.nonneg _ y)
            (sub_nonpos.mpr (ih.trans_le (hle_all y)))
        have hall_zero : ∀ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
            b (γ i.castSucc) y * (u (γ i.castSucc) - u y) = 0 := by
          by_contra hnot; push Not at hnot
          obtain ⟨y₀, hy₀, hne0⟩ := hnot
          exact hsum_nn.not_gt ((Finset.sum_lt_sum (fun y hy ↦ hterm_nonpos y hy)
            ⟨y₀, hy₀, (hterm_nonpos y₀ hy₀).lt_of_ne hne0⟩).trans_eq Finset.sum_const_zero)
        have hadj := hpath.adj i
        have hzero := hall_zero (γ i.succ) ((hlf.finite_adj (γ i.castSucc)).mem_toFinset.mpr hadj)
        rcases mul_eq_zero.mp hzero with hb0 | hsub0
        · exact False.elim ((graphAdj_iff.mp hadj).ne' hb0)
        · linarith [sub_eq_zero.mp hsub0]
    have ha_eq := hconst (Fin.last n); rw [hγn] at ha_eq
    exact (ha_eq ▸ hua).not_gt humin_neg
  · exact hu_out x hxK

/-- Existence and uniqueness of the punctured Dirichlet solution on any finite connected subset
`Kset` containing `a`, over every ordered field `K`. -/
theorem existsUnique_isDirichletSolution {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    ∃! v : V → K, IsDirichletSolution b Kset a v := by
  classical
  have huniq : ∀ v₁ v₂ : V → K,
      IsDirichletSolution b Kset a v₁ → IsDirichletSolution b Kset a v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂; ext x
    have h12 : 0 ≤ (v₁ - v₂) x := nonneg_of_laplacian_nonneg_punctured hb hlf hK hconn ha
      (fun z hz hza ↦ by
        rw [graphLaplacian_sub hb hlf, hv₁.1 z hz hza, hv₂.1 z hz hza, sub_zero])
      (by simp [hv₁.2.1, hv₂.2.1]) (fun z hz ↦ by simp [hv₁.2.2 z hz, hv₂.2.2 z hz]) x
    have h21 : 0 ≤ (v₂ - v₁) x := nonneg_of_laplacian_nonneg_punctured hb hlf hK hconn ha
      (fun z hz hza ↦ by
        rw [graphLaplacian_sub hb hlf, hv₂.1 z hz hza, hv₁.1 z hz hza, sub_zero])
      (by simp [hv₁.2.1, hv₂.2.1]) (fun z hz ↦ by simp [hv₁.2.2 z hz, hv₂.2.2 z hz]) x
    simp only [Pi.sub_apply] at h12 h21; linarith
  let I : Set V := {x | x ∈ Kset ∧ x ≠ a}
  have hI_fin : I.Finite := hK.subset fun x hx ↦ hx.1
  let _ : Fintype I := hI_fin.fintype
  let L : (I → K) →ₗ[K] (I → K) :=
    { toFun := fun w x ↦ graphLaplacian b (extZero I w) x.1
      map_add' := fun w₁ w₂ ↦ by
        ext x
        have hext : extZero I (w₁ + w₂) = extZero I w₁ + extZero I w₂ := by
          ext z; by_cases hz : z ∈ I <;> simp [extZero_of_mem, extZero_of_notMem, hz]
        rw [hext, graphLaplacian_add hb hlf]; rfl
      map_smul' := fun c w ↦ by
        ext x
        have hext : extZero I (c • w) = c • extZero I w := by
          ext z; by_cases hz : z ∈ I <;> simp [extZero_of_mem, extZero_of_notMem, hz]
        rw [hext, graphLaplacian_smul]; rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw; rw [LinearMap.mem_ker] at hw; ext x; simp only [Pi.zero_apply]
    have h1 : 0 ≤ extZero I w x.1 := nonneg_of_laplacian_nonneg_punctured hb hlf hK hconn ha
      (fun z hz hza ↦ (congrFun hw ⟨z, hz, hza⟩).symm.le)
      (by rw [extZero_of_notMem I w (fun h ↦ h.2 rfl)])
      (fun z hz ↦ by rw [extZero_of_notMem I w (fun h ↦ hz h.1)]) x.1
    have h2 : 0 ≤ (-extZero I w) x.1 := nonneg_of_laplacian_nonneg_punctured hb hlf hK hconn ha
      (fun z hz hza ↦ by
        have hzx : graphLaplacian b (extZero I w) z = 0 := congrFun hw ⟨z, hz, hza⟩
        rw [graphLaplacian_neg]; linarith)
      (by simp [extZero_of_notMem I w (fun h ↦ h.2 rfl)])
      (fun z hz ↦ by simp [extZero_of_notMem I w (fun h ↦ hz h.1)]) x.1
    rw [extZero_coe] at h1; simp only [Pi.neg_apply, extZero_coe] at h2; linarith
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj
    (fun x : I ↦ -graphLaplacian b (Pi.single a 1) x.1)
  let e_a : V → K := Pi.single a 1
  have hsol : IsDirichletSolution b Kset a (e_a + extZero I w) :=
    ⟨fun x hx hxa ↦ by
      rw [graphLaplacian_add hb hlf]
      have hwx := congrFun hw ⟨x, hx, hxa⟩; dsimp [L, e_a] at hwx ⊢; linarith,
     by simp [e_a, extZero_of_notMem I w (fun h ↦ h.2 rfl)],
     fun x hxK ↦ by
      have hxa : x ≠ a := fun h ↦ hxK (h ▸ ha)
      simp [e_a, hxa, extZero_of_notMem I w (fun h ↦ hxK h.1)]⟩
  exact ⟨e_a + extZero I w, hsol, fun v' hv' ↦ (huniq _ v' hsol hv').symm⟩

/-- Solution of the punctured Dirichlet problem on `Kset` centered at `a` (returning `0` outside
the domain hypotheses so sequences `fun n ↦ dirichletSol b (Kseq n) a` are non-dependent). -/
noncomputable def dirichletSol (b : V → V → K) (Kset : Set V) (a : V) : V → K := by
  classical
  exact if h : IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
      IsConnectedSubset b Kset ∧ a ∈ Kset then
    Classical.choose (existsUnique_isDirichletSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

theorem dirichletSol_def (b : V → V → K) (Kset : Set V) (a : V) :
    dirichletSol b Kset a = (by
      classical
      exact if h : IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
          IsConnectedSubset b Kset ∧ a ∈ Kset then
        Classical.choose (existsUnique_isDirichletSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      else 0) := by rfl

theorem dirichletSol_eq_zero_of_not {b : V → V → K} {Kset : Set V} {a : V}
    (h : ¬ (IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
      IsConnectedSubset b Kset ∧ a ∈ Kset)) :
    dirichletSol b Kset a = 0 := by
  classical simp [dirichletSol_def, h]

/-- `dirichletSol b Kset a` solves the punctured Dirichlet problem whenever `b` is a locally finite
weighted graph and `Kset` is finite, connected, and contains `a`. -/
theorem dirichletSol_isDirichletSolution {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    IsDirichletSolution b Kset a (dirichletSol b Kset a) := by
  classical
  have h : IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
      IsConnectedSubset b Kset ∧ a ∈ Kset := ⟨hb, hlf, hK, hconn, ha⟩
  rw [dirichletSol_def]; simp only [h]
  exact (Classical.choose_spec (existsUnique_isDirichletSolution hb hlf hK hconn ha)).1

/-- Uniqueness characterization: any solution of the punctured Dirichlet problem equals
`dirichletSol b Kset a`. -/
theorem eq_dirichletSol_of_isDirichletSolution {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {v : V → K}
    (hv : IsDirichletSolution b Kset a v) :
    v = dirichletSol b Kset a := by
  classical
  have h : IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
      IsConnectedSubset b Kset ∧ a ∈ Kset := ⟨hb, hlf, hK, hconn, ha⟩
  rw [dirichletSol_def]; simp only [h]
  exact (Classical.choose_spec (existsUnique_isDirichletSolution hb hlf hK hconn ha)).2 v hv

/-- Value `dirichletSol b Kset a a = 1` at the base vertex `a ∈ Kset`. -/
theorem dirichletSol_self {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    dirichletSol b Kset a a = 1 :=
  (dirichletSol_isDirichletSolution hb hlf hK hconn ha).apply_self

/-- Vanishing `dirichletSol b Kset a x = 0` outside `Kset`. -/
theorem dirichletSol_of_notMem {b : V → V → K} (Kset : Set V) (a : V) {x : V} (hx : x ∉ Kset) :
    dirichletSol b Kset a x = 0 := by
  classical
  rw [dirichletSol_def]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_isDirichletSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).1.apply_of_notMem hx
  · rfl

/-- Harmonicity `Δ (dirichletSol b Kset a) x = 0` on `Kset \ {a}`. -/
theorem dirichletSol_laplacian_eq_zero {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {x : V}
    (hx : x ∈ Kset) (hxa : x ≠ a) :
    graphLaplacian b (dirichletSol b Kset a) x = 0 :=
  (dirichletSol_isDirichletSolution hb hlf hK hconn ha).laplacian_eq_zero hx hxa

/-- `dirichletSol b Kset a` has finite support unconditionally. -/
theorem hasFiniteSupport_dirichletSol (b : V → V → K) (Kset : Set V) (a : V) :
    (Function.support (dirichletSol b Kset a)).Finite := by
  classical
  rw [dirichletSol_def]; split_ifs with h
  · exact ((Classical.choose_spec
      (existsUnique_isDirichletSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).1).hasFiniteSupport
      h.2.2.1
  · simp

/-- Nonnegativity `0 ≤ dirichletSol b Kset a x` for every `x : V`. -/
theorem dirichletSol_nonneg (b : V → V → K) (Kset : Set V) (a x : V) :
    0 ≤ dirichletSol b Kset a x := by
  classical
  by_cases h : IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
      IsConnectedSubset b Kset ∧ a ∈ Kset
  · have hv := dirichletSol_isDirichletSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    exact nonneg_of_laplacian_nonneg_punctured h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (fun z hz hza ↦ (hv.laplacian_eq_zero hz hza).symm.le)
      (hv.apply_self ▸ zero_le_one) (fun z hz ↦ (hv.apply_of_notMem hz).symm.le) x
  · simp [dirichletSol_eq_zero_of_not h]

/-- Upper bound `dirichletSol b Kset a x ≤ 1` for every `x : V`. -/
theorem dirichletSol_le_one (b : V → V → K) (Kset : Set V) (a x : V) :
    dirichletSol b Kset a x ≤ 1 := by
  classical
  by_cases h : IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧ Kset.Finite ∧
      IsConnectedSubset b Kset ∧ a ∈ Kset
  · have hv := dirichletSol_isDirichletSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    have hnn := nonneg_of_laplacian_nonneg_punctured h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (u := (fun _ ↦ (1 : K)) - dirichletSol b Kset a)
      (fun z hz hza ↦ by
        rw [graphLaplacian_sub h.1 h.2.1, graphLaplacian_const, hv.laplacian_eq_zero hz hza,
          sub_zero])
      (by simp [hv.apply_self]) (fun z hz ↦ by simp [hv.apply_of_notMem hz]) x
    simp only [Pi.sub_apply] at hnn; linarith
  · simp [dirichletSol_eq_zero_of_not h]

/-- Strict interior positivity `0 < dirichletSol b Kset a x` for every `x ∈ Kset`. -/
theorem dirichletSol_pos {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {x : V} (hx : x ∈ Kset) :
    0 < dirichletSol b Kset a x := by
  let v := dirichletSol b Kset a
  have hv : IsDirichletSolution b Kset a v := dirichletSol_isDirichletSolution hb hlf hK hconn ha
  refine (dirichletSol_nonneg b Kset a x).lt_of_ne' fun hx0 ↦ ?_
  obtain ⟨n, γ, hγ0, hγn, hpath⟩ := hconn.exists_path hx ha
  have hall0 : ∀ k : Fin (n + 1), v (γ k) = 0 := by
    intro k; induction k using Fin.induction with
    | zero => simpa [hγ0] using hx0
    | succ i ih =>
      have hiK : γ i.castSucc ∈ Kset := hpath.mem i.castSucc
      have hia : γ i.castSucc ≠ a := fun heq ↦ by
        have hva0 : v a = 0 := heq ▸ ih
        linarith [hv.apply_self]
      have hsum0 : ∑ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
          b (γ i.castSucc) y * (v (γ i.castSucc) - v y) = 0 := by
        rw [← vertexWeight_mul_graphLaplacian_eq_sum hb hlf, hv.laplacian_eq_zero hiK hia, mul_zero]
      have hnonneg : ∀ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
          0 ≤ b (γ i.castSucc) y * v y := fun y _ ↦
        mul_nonneg (hb.nonneg _ y) (dirichletSol_nonneg b Kset a y)
      have hsum0' : ∑ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
          b (γ i.castSucc) y * v y = 0 := by
        have hneg : ∑ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset,
            b (γ i.castSucc) y * (v (γ i.castSucc) - v y) =
            - ∑ y ∈ (hlf.finite_adj (γ i.castSucc)).toFinset, b (γ i.castSucc) y * v y := by
          rw [ih, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        linarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0' (γ i.succ)
        ((hlf.finite_adj (γ i.castSucc)).mem_toFinset.mpr (hpath.adj i))
      exact (mul_eq_zero.mp hy0).resolve_left (graphAdj_iff.mp (hpath.adj i)).ne'
  have ha0 := hall0 (Fin.last n); rw [hγn, hv.apply_self] at ha0; exact one_ne_zero ha0

/-- Energy identity `Q(v) = Δ v(a) * b(a)` for the punctured Dirichlet solution `v`. -/
theorem energyForm_dirichletSol {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    energyForm b (dirichletSol b Kset a) =
      graphLaplacian b (dirichletSol b Kset a) a * vertexWeight b a := by
  classical
  let v := dirichletSol b Kset a
  have hv : IsDirichletSolution b Kset a v := dirichletSol_isDirichletSolution hb hlf hK hconn ha
  rw [energyForm_def, ← finsum_vertexWeight_mul_graphLaplacian hb hlf v (hv.hasFiniteSupport hK)]
  have hsingle : ∀ x : V, vertexWeight b x * v x * graphLaplacian b v x =
      if x = a then graphLaplacian b v a * vertexWeight b a else 0 := fun x ↦ by
    rcases eq_or_ne x a with rfl | hne
    · rw [hv.apply_self]; simp [mul_comm]
    · by_cases hxK : x ∈ Kset
      · simp [hne, hv.laplacian_eq_zero hxK hne]
      · simp [hne, hv.apply_of_notMem hxK]
  simp_rw [hsingle, ← finsum_eq_if, finsum_cond_eq_left]; rfl

/-- Boundary flux identity `Δ v(a) * b(a) = - ∑ᶠ x ∈ Ksetᶜ, Δ v(x) * b(x)`. -/
theorem dirichletSol_laplacian_mul_vertexWeight_eq_neg_finsum {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    graphLaplacian b (dirichletSol b Kset a) a * vertexWeight b a =
      - ∑ᶠ x ∈ Ksetᶜ, graphLaplacian b (dirichletSol b Kset a) x * vertexWeight b x := by
  let v := dirichletSol b Kset a
  have hv : IsDirichletSolution b Kset a v := dirichletSol_isDirichletSolution hb hlf hK hconn ha
  have hfin := hasFiniteSupport_graphLaplacian_mul_vertexWeight hb hlf (hv.hasFiniteSupport hK)
  have hzero := finsum_graphLaplacian_mul_vertexWeight_eq_zero hb hlf (hv.hasFiniteSupport hK)
  have hsplit : (∑ᶠ x, graphLaplacian b v x * vertexWeight b x) =
      (∑ᶠ x ∈ Kset, graphLaplacian b v x * vertexWeight b x) +
        ∑ᶠ x ∈ Ksetᶜ, graphLaplacian b v x * vertexWeight b x := by
    rw [← finsum_mem_union' disjoint_compl_right (hfin.subset Set.inter_subset_right)
      (hfin.subset Set.inter_subset_right), Set.union_compl_self, finsum_mem_univ]
  have hK_eq : (∑ᶠ x ∈ Kset, graphLaplacian b v x * vertexWeight b x) =
      graphLaplacian b v a * vertexWeight b a := by
    rw [← finsum_mem_singleton (f := fun x ↦ graphLaplacian b v x * vertexWeight b x) (a := a)]
    refine finsum_mem_inter_support_eq' _ _ _ fun x hx ↦ ⟨fun hxK ↦ ?_, fun hxa ↦ hxa ▸ ha⟩
    by_contra hxa; exact hx (by simp [hv.laplacian_eq_zero hxK hxa])
  rw [hsplit, hK_eq] at hzero; linarith

/-- Pythagorean identity `Q(f) = Q(v) + Q(f - v)` for any finitely supported competitor `f` with
`f a = 1` and `f = 0` outside `Kset`. -/
theorem energyForm_eq_add_sub_dirichletSol {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {f : V → K}
    (hf : (Function.support f).Finite) (hfa : f a = 1) (hfK : ∀ x, x ∉ Kset → f x = 0) :
    energyForm b f =
      energyForm b (dirichletSol b Kset a) + energyForm b (f - dirichletSol b Kset a) := by
  let v := dirichletSol b Kset a
  have hv : IsDirichletSolution b Kset a v := dirichletSol_isDirichletSolution hb hlf hK hconn ha
  have hvf : (Function.support v).Finite := hv.hasFiniteSupport hK
  have hwf : (Function.support (f - v)).Finite := (hf.union hvf).subset (Function.support_sub f v)
  have horth : energyBilin b v (f - v) = 0 := by
    rw [← finsum_vertexWeight_mul_graphLaplacian hb hlf v hwf]
    refine finsum_eq_zero_of_forall_eq_zero fun x ↦ ?_
    rcases eq_or_ne x a with rfl | hxa
    · simp [hfa, hv.apply_self]
    · by_cases hxK : x ∈ Kset
      · simp [hv.laplacian_eq_zero hxK hxa]
      · simp [hfK x hxK, hv.apply_of_notMem hxK]
  have heq : f = v + (f - v) := by ext x; simp
  conv_lhs => rw [heq]
  rw [energyForm_add hb hlf hvf hwf, horth]; ring

/-- Dirichlet's principle: `dirichletSol b Kset a` minimizes the energy `Q(f)` among all finitely
supported functions `f` with `f a = 1` and `f = 0` outside `Kset`. -/
theorem energyForm_dirichletSol_le {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {f : V → K}
    (hf : (Function.support f).Finite) (hfa : f a = 1) (hfK : ∀ x, x ∉ Kset → f x = 0) :
    energyForm b (dirichletSol b Kset a) ≤ energyForm b f := by
  rw [energyForm_eq_add_sub_dirichletSol hb hlf hK hconn ha hf hfa hfK]
  linarith [energyForm_nonneg hb (f - dirichletSol b Kset a)]

/-- Domain monotonicity of the Dirichlet solution: if `a ∈ Kset ⊆ Lset`, then
`dirichletSol b Kset a x ≤ dirichletSol b Lset a x` for every `x : V`. -/
theorem dirichletSol_mono {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset Lset : Set V} (hK : Kset.Finite) (hL : Lset.Finite)
    (hconnK : IsConnectedSubset b Kset) (hconnL : IsConnectedSubset b Lset) {a : V}
    (ha : a ∈ Kset) (hKL : Kset ⊆ Lset) (x : V) :
    dirichletSol b Kset a x ≤ dirichletSol b Lset a x := by
  have hvK := dirichletSol_isDirichletSolution hb hlf hK hconnK ha
  have hvL := dirichletSol_isDirichletSolution hb hlf hL hconnL (hKL ha)
  have hnn := nonneg_of_laplacian_nonneg_punctured hb hlf hK hconnK ha
    (u := dirichletSol b Lset a - dirichletSol b Kset a)
    (fun z hz hza ↦ by
      rw [graphLaplacian_sub hb hlf, hvL.laplacian_eq_zero (hKL hz) hza,
        hvK.laplacian_eq_zero hz hza, sub_zero])
    (by simp [hvL.apply_self, hvK.apply_self])
    (fun z hz ↦ by simp [hvK.apply_of_notMem hz, dirichletSol_nonneg b Lset a z]) x
  simp only [Pi.sub_apply] at hnn; linarith

/-! ### Renormalized Dirichlet problem and proper-subset invertibility -/

/-- When `b` is connected and `Kset ≠ Set.univ`, `0 < Δ v(a)` for `v = dirichletSol b Kset a`. -/
theorem dirichletSol_laplacian_pos {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) :
    0 < graphLaplacian b (dirichletSol b Kset a) a := by
  obtain ⟨z, hzK⟩ : ∃ z, z ∉ Kset := Set.ne_univ_iff_exists_notMem Kset |>.mp hne
  have _ : Nontrivial V := ⟨⟨a, z, fun h ↦ hzK (h ▸ ha)⟩⟩
  let v := dirichletSol b Kset a
  have hv : IsDirichletSolution b Kset a v :=
    dirichletSol_isDirichletSolution hg.isWeighted hg.isLocallyFinite hK hconn ha
  have hQ_pos : 0 < energyForm b v := by
    refine (energyForm_nonneg hg.isWeighted v).lt_of_ne' fun hQ0 ↦ ?_
    have hconst : ∀ x y : V, GraphAdj b x y → v x = v y :=
      (energyForm_eq_zero_iff hg.isWeighted hg.isLocallyFinite (hv.hasFiniteSupport hK)).mp hQ0
    obtain ⟨n, γ, hγ0, hγn, hpath⟩ := hg.isConnected.exists_path a z
    have hall1 : ∀ k : Fin (n + 1), v (γ k) = 1 := by
      intro k; induction k using Fin.induction with
      | zero => simpa [hγ0] using hv.apply_self
      | succ i ih => exact (hconst _ _ (hpath.adj i)).symm.trans ih
    have hz1 := hall1 (Fin.last n); rw [hγn, hv.apply_of_notMem hzK] at hz1; exact zero_ne_one hz1
  rw [energyForm_dirichletSol hg.isWeighted hg.isLocallyFinite hK hconn ha] at hQ_pos
  exact pos_of_mul_pos_left hQ_pos (vertexWeight_nonneg hg.isWeighted a)

/-- Discrete minimum principle for the restricted Laplacian `Δ_Kset` on any proper finite subset
`Kset ≠ Set.univ` of a connected locally finite weighted graph. -/
theorem nonneg_of_restrictLaplacian_nonneg {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hne : Kset ≠ Set.univ) {g : Kset → K}
    (hsuper : ∀ x : Kset, 0 ≤ restrictLaplacian b Kset g x) (x : Kset) :
    0 ≤ g x := by
  obtain ⟨zout, hzout⟩ : ∃ z, z ∉ Kset := Set.ne_univ_iff_exists_notMem Kset |>.mp hne
  let u := extZero Kset g
  by_contra hneg; push Not at hneg
  have hux : u x.1 < 0 := by simpa [u] using hneg
  obtain ⟨xmin, hxmin_mem, hmin_le⟩ :=
    hK.toFinset.exists_min_image u ⟨x.1, hK.mem_toFinset.mpr x.2⟩
  have humin_neg : u xmin < 0 := (hmin_le x.1 (hK.mem_toFinset.mpr x.2)).trans_lt hux
  have hle_all : ∀ y : V, u xmin ≤ u y := fun y ↦ by
    by_cases hyK : y ∈ Kset
    · exact hmin_le y (hK.mem_toFinset.mpr hyK)
    · simp [u, extZero_of_notMem Kset g hyK, humin_neg.le]
  obtain ⟨n, γ, hγ0, hγn, hpath⟩ := hg.isConnected.exists_path xmin zout
  have hconst : ∀ k : Fin (n + 1), u (γ k) = u xmin := by
    intro k; induction k using Fin.induction with
    | zero => simp [hγ0]
    | succ i ih =>
      have hiK : γ i.castSucc ∈ Kset := by
        by_contra hnot; have h0 : u (γ i.castSucc) = 0 := extZero_of_notMem Kset g hnot; linarith
      have hsup_i : 0 ≤ graphLaplacian b u (γ i.castSucc) := by
        simpa [u] using hsuper ⟨γ i.castSucc, hiK⟩
      have hsum_nn : 0 ≤ ∑ y ∈ (hg.isLocallyFinite.finite_adj (γ i.castSucc)).toFinset,
          b (γ i.castSucc) y * (u (γ i.castSucc) - u y) := by
        rw [← vertexWeight_mul_graphLaplacian_eq_sum hg.isWeighted hg.isLocallyFinite]
        exact mul_nonneg (vertexWeight_nonneg hg.isWeighted _) hsup_i
      have hterm_nonpos : ∀ y ∈ (hg.isLocallyFinite.finite_adj (γ i.castSucc)).toFinset,
          b (γ i.castSucc) y * (u (γ i.castSucc) - u y) ≤ 0 := fun y _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hg.isWeighted.nonneg _ y)
          (sub_nonpos.mpr (ih.trans_le (hle_all y)))
      have hall_zero : ∀ y ∈ (hg.isLocallyFinite.finite_adj (γ i.castSucc)).toFinset,
          b (γ i.castSucc) y * (u (γ i.castSucc) - u y) = 0 := by
        by_contra hnot; push Not at hnot
        obtain ⟨y₀, hy₀, hne0⟩ := hnot
        exact hsum_nn.not_gt ((Finset.sum_lt_sum (fun y hy ↦ hterm_nonpos y hy)
          ⟨y₀, hy₀, (hterm_nonpos y₀ hy₀).lt_of_ne hne0⟩).trans_eq Finset.sum_const_zero)
      have hadj := hpath.adj i
      have hzero := hall_zero (γ i.succ)
        ((hg.isLocallyFinite.finite_adj (γ i.castSucc)).mem_toFinset.mpr hadj)
      rcases mul_eq_zero.mp hzero with hb0 | hsub0
      · exact False.elim ((graphAdj_iff.mp hadj).ne' hb0)
      · linarith [sub_eq_zero.mp hsub0]
  have hout_eq := hconst (Fin.last n)
  have hout0 : u zout = 0 := extZero_of_notMem Kset g hzout
  rw [hγn, hout0] at hout_eq
  exact humin_neg.ne hout_eq.symm

end DirichletProblem

section RestrictLinearMap

variable {V K : Type*} [Field K] [LinearOrder K]

/-- `K`-linear map bundling `restrictLaplacian b U`. -/
noncomputable def restrictLaplacianLinearMap {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) : (U → K) →ₗ[K] (U → K) where
  toFun := restrictLaplacian b U
  map_add' g₁ g₂ := by
    ext x
    have hext : extZero U (g₁ + g₂) = extZero U g₁ + extZero U g₂ := by
      ext z; by_cases hz : z ∈ U <;> simp [extZero_of_mem, extZero_of_notMem, hz]
    simp [hext, graphLaplacian_add hb hlf]
  map_smul' c g := by
    ext x
    have hext : extZero U (c • g) = c • extZero U g := by
      ext z; by_cases hz : z ∈ U <;> simp [extZero_of_mem, extZero_of_notMem, hz]
    simp [hext, graphLaplacian_smul]

@[simp]
theorem restrictLaplacianLinearMap_apply {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (g : U → K) :
    restrictLaplacianLinearMap hb hlf U g = restrictLaplacian b U g := by rfl

end RestrictLinearMap

section RenormDirichlet

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On any proper finite subset `Kset ≠ Set.univ` of a connected locally finite weighted graph,
`restrictLaplacian b Kset` is bijective. -/
theorem restrictLaplacian_bijective {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hne : Kset ≠ Set.univ) :
    Function.Bijective (restrictLaplacian b Kset) := by
  classical
  let _ : Fintype Kset := hK.fintype
  let L := restrictLaplacianLinearMap hg.isWeighted hg.isLocallyFinite Kset
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg0; rw [LinearMap.mem_ker] at hg0; ext x; simp only [Pi.zero_apply]
    have h1 : 0 ≤ g x := nonneg_of_restrictLaplacian_nonneg hg hK hne
      (fun z ↦ (congrFun hg0 z).symm.le) x
    have h2 : 0 ≤ (-g) x := nonneg_of_restrictLaplacian_nonneg hg hK hne
      (fun z ↦ by
        have hz : L (-g) z = 0 := by rw [map_neg, hg0, neg_zero, Pi.zero_apply]
        exact hz.symm.le) x
    simp only [Pi.neg_apply] at h2; linarith
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Linear equivalence `Δ_Kset : (Kset → K) ≃ₗ[K] (Kset → K)` for a proper finite subset
`Kset ≠ Set.univ`. -/
noncomputable def restrictLaplacianLinearEquiv {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hne : Kset ≠ Set.univ) :
    (Kset → K) ≃ₗ[K] (Kset → K) :=
  LinearEquiv.ofBijective (restrictLaplacianLinearMap hg.isWeighted hg.isLocallyFinite Kset)
    (restrictLaplacian_bijective hg hK hne)

@[simp]
theorem restrictLaplacianLinearEquiv_apply {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hne : Kset ≠ Set.univ) (g : Kset → K) :
    restrictLaplacianLinearEquiv hg hK hne g = restrictLaplacian b Kset g := by rfl

/-- Positivity of `Δ_Kset⁻¹`: if `0 ≤ g` pointwise on `Kset`, then `0 ≤ Δ_Kset⁻¹ g` pointwise. -/
theorem restrictLaplacianLinearEquiv_symm_nonneg {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hne : Kset ≠ Set.univ) {g : Kset → K}
    (hg_nn : ∀ x : Kset, 0 ≤ g x) (x : Kset) :
    0 ≤ (restrictLaplacianLinearEquiv hg hK hne).symm g x := by
  refine nonneg_of_restrictLaplacian_nonneg hg hK hne (fun z ↦ ?_) x
  have hz := congrFun ((restrictLaplacianLinearEquiv hg hK hne).apply_symm_apply g) z
  rw [restrictLaplacianLinearEquiv_apply] at hz; exact hz ▸ hg_nn z

/-- Solution `ṽ(x) = v(x) / Δ v(a)` of the renormalized Dirichlet problem `Δ_Kset ṽ = 1_a`. -/
noncomputable def renormDirichletSol (b : V → V → K) (Kset : Set V) (a : V) (x : Kset) : K :=
  dirichletSol b Kset a x / graphLaplacian b (dirichletSol b Kset a) a

theorem renormDirichletSol_def (b : V → V → K) (Kset : Set V) (a : V) (x : Kset) :
    renormDirichletSol b Kset a x =
      dirichletSol b Kset a x / graphLaplacian b (dirichletSol b Kset a) a := by rfl

/-- `renormDirichletSol b Kset a` solves `Δ_Kset ṽ = 1_a` when `Kset ≠ Set.univ`. -/
theorem restrictLaplacian_renormDirichletSol {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) :
    restrictLaplacian b Kset (renormDirichletSol b Kset a) =
      by classical exact Pi.single ⟨a, ha⟩ 1 := by
  classical
  have hpos := dirichletSol_laplacian_pos hg hK hconn ha hne
  have hv := dirichletSol_isDirichletSolution hg.isWeighted hg.isLocallyFinite hK hconn ha
  have hext : extZero Kset (renormDirichletSol b Kset a) =
      (graphLaplacian b (dirichletSol b Kset a) a)⁻¹ • dirichletSol b Kset a := by
    ext z; by_cases hz : z ∈ Kset
    · simp [extZero_of_mem Kset _ hz, renormDirichletSol_def, div_eq_inv_mul]
    · simp [extZero_of_notMem Kset _ hz, hv.apply_of_notMem hz]
  ext x; rw [restrictLaplacian_apply, hext, graphLaplacian_smul]
  rcases eq_or_ne x ⟨a, ha⟩ with rfl | hxa
  · simp [inv_mul_cancel₀ hpos.ne']
  · have hx_ne : (x : V) ≠ a := fun h ↦ hxa (Subtype.ext h)
    simp [hxa, hv.laplacian_eq_zero x.2 hx_ne]

/-- Unique solvability of the renormalized Dirichlet problem `Δ_Kset ṽ = 1_a` for proper subsets
`Kset ≠ Set.univ`. -/
theorem existsUnique_renormDirichlet {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) :
    ∃! v : Kset → K,
      restrictLaplacian b Kset v = (by classical exact Pi.single ⟨a, ha⟩ 1) :=
  ⟨renormDirichletSol b Kset a, restrictLaplacian_renormDirichletSol hg hK hconn ha hne,
    fun _ hv ↦ (restrictLaplacian_bijective hg hK hne).1
      (hv.trans (restrictLaplacian_renormDirichletSol hg hK hconn ha hne).symm)⟩

/-- Inverse-operator formula `ṽ = Δ_Kset⁻¹ 1_a` for `Kset ≠ Set.univ`. -/
theorem renormDirichletSol_eq_symm {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) :
    renormDirichletSol b Kset a =
      (restrictLaplacianLinearEquiv hg hK hne).symm
        (by classical exact Pi.single ⟨a, ha⟩ 1) := by
  apply (restrictLaplacianLinearEquiv hg hK hne).injective
  rw [restrictLaplacianLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    restrictLaplacian_renormDirichletSol hg hK hconn ha hne]

/-- Strict interior positivity `0 < ṽ(x)` on `Kset` when `Kset ≠ Set.univ`. -/
theorem renormDirichletSol_pos {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) (x : Kset) :
    0 < renormDirichletSol b Kset a x :=
  div_pos (dirichletSol_pos hg.isWeighted hg.isLocallyFinite hK hconn ha x.2)
    (dirichletSol_laplacian_pos hg hK hconn ha hne)

/-- Nonnegativity `0 ≤ ṽ(x)` on `Kset` when `Kset ≠ Set.univ`. -/
theorem renormDirichletSol_nonneg {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) (x : Kset) :
    0 ≤ renormDirichletSol b Kset a x :=
  (renormDirichletSol_pos hg hK hconn ha hne x).le

/-- Inverse formula `v(x) = ṽ(x) / ṽ(a)` on `Kset` when `Kset ≠ Set.univ`. -/
theorem dirichletSol_eq_renormDirichletSol_div {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) (x : Kset) :
    dirichletSol b Kset a x =
      renormDirichletSol b Kset a x / renormDirichletSol b Kset a ⟨a, ha⟩ := by
  have hpos := dirichletSol_laplacian_pos hg hK hconn ha hne
  have hva := dirichletSol_self hg.isWeighted hg.isLocallyFinite hK hconn ha
  rw [renormDirichletSol_def, renormDirichletSol_def]
  change dirichletSol b Kset a x =
    (dirichletSol b Kset a x / graphLaplacian b (dirichletSol b Kset a) a) /
      (dirichletSol b Kset a a / graphLaplacian b (dirichletSol b Kset a) a)
  rw [hva]; field_simp [hpos.ne']

/-- Unit-weight two-vertex graph on `Fin 2` over `ℝ` witnessing non-invertibility of `Δ_univ`. -/
def fin2UnitGraph (i j : Fin 2) : ℝ := if i = j then 0 else 1

/-- `fin2UnitGraph` satisfies `IsOrderedFieldGraph` while `Set.univ` is finite and connected. -/
theorem isOrderedFieldGraph_fin2UnitGraph : IsOrderedFieldGraph fin2UnitGraph := by
  refine isOrderedFieldGraph_iff.mpr
    ⟨isWeightedGraph_iff.mpr ⟨fun i j ↦ by dsimp [fin2UnitGraph]; split_ifs <;> norm_num,
      fun i j ↦ by dsimp [fin2UnitGraph]; split_ifs with h1 h2 <;> first | rfl | omega,
      fun i ↦ by simp [fin2UnitGraph]⟩,
     isConnectedGraph_iff.mpr fun x y ↦ ?_,
     isLocallyFiniteGraph_iff.mpr fun _ ↦ Set.toFinite _⟩
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
  · refine ⟨1, ![x, y], rfl, rfl, isGraphPath_iff.mpr ⟨fun _ ↦ trivial, fun i ↦ ?_⟩⟩
    rw [Fin.eq_zero i]; simp [fin2UnitGraph, hne]

/-- Full-graph counterexample (invertibility): on `fin2UnitGraph` with `Kset = Set.univ`, `b` is a
connected locally finite weighted graph and `Set.univ` is finite and connected, yet
`restrictLaplacian fin2UnitGraph Set.univ` is not bijective. -/
theorem not_bijective_restrictLaplacian_univ_fin2 :
    IsOrderedFieldGraph fin2UnitGraph ∧
      (Set.univ : Set (Fin 2)).Finite ∧
      IsConnectedSubset fin2UnitGraph Set.univ ∧
      ¬ Function.Bijective (restrictLaplacian fin2UnitGraph Set.univ) := by
  refine ⟨isOrderedFieldGraph_fin2UnitGraph, Set.finite_univ,
    isConnectedSubset_univ_iff.mpr isOrderedFieldGraph_fin2UnitGraph.isConnected, fun hbij ↦ ?_⟩
  have h1 : restrictLaplacian fin2UnitGraph Set.univ (fun _ ↦ 1) = 0 := by
    ext x
    have hext : extZero (Set.univ : Set (Fin 2)) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      ext z; simp [extZero_of_mem _ _ (Set.mem_univ z)]
    simp [hext]
  have h0 : restrictLaplacian fin2UnitGraph Set.univ 0 = 0 := by
    ext x
    have hext : extZero (Set.univ : Set (Fin 2)) (0 : ↥(Set.univ : Set (Fin 2)) → ℝ) = 0 := by
      ext z; simp [extZero_of_mem _ _ (Set.mem_univ z)]
    simp [hext]
  exact one_ne_zero (congrFun (hbij.1 (h1.trans h0.symm)) ⟨0, trivial⟩)

/-- Full-graph counterexample (solvability): on `fin2UnitGraph` with `Kset = Set.univ` and `a = 0`,
the renormalized Dirichlet problem `Δ_univ ṽ = 1_0` has no solution. -/
theorem not_exists_renormDirichlet_univ_fin2 :
    ¬ ∃ v : ↥(Set.univ : Set (Fin 2)) → ℝ,
      restrictLaplacian fin2UnitGraph Set.univ v = Pi.single ⟨0, Set.mem_univ 0⟩ 1 := by
  rintro ⟨v, hv⟩
  have hw0 : vertexWeight fin2UnitGraph 0 = 1 := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_two]; norm_num [fin2UnitGraph]
  have hw1 : vertexWeight fin2UnitGraph 1 = 1 := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_two]; norm_num [fin2UnitGraph]
  have hdiv := finsum_graphLaplacian_mul_vertexWeight_eq_zero
    isOrderedFieldGraph_fin2UnitGraph.isWeighted
    isOrderedFieldGraph_fin2UnitGraph.isLocallyFinite
    (Set.toFinite (Function.support (extZero Set.univ v)))
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two, hw0, hw1, mul_one, mul_one] at hdiv
  have hv0 : graphLaplacian fin2UnitGraph (extZero Set.univ v) 0 = 1 := by
    simpa using congrFun hv ⟨0, Set.mem_univ 0⟩
  have hv1 : graphLaplacian fin2UnitGraph (extZero Set.univ v) 1 = 0 := by
    have hne : (⟨1, Set.mem_univ 1⟩ : ↥(Set.univ : Set (Fin 2))) ≠ ⟨0, Set.mem_univ 0⟩ := by
      decide
    simpa [hne] using congrFun hv ⟨1, Set.mem_univ 1⟩
  linarith

end RenormDirichlet

end Papers.arxiv_2406_17344

end
