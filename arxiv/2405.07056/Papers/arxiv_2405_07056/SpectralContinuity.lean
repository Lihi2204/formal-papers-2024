module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.WeightedGroundState
public import Papers.arxiv_2405_07056.P2Laplacian

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spectral Energy Functionals and Nondegenerate Pencil Spectral Continuity

Formalizes `\mathcal{E}_{p,k}` (`\eqref{Higher_energy_functions}`), `\mathcal{L}_{k,E}`,
Fréchet derivatives of `edgeMass`/`nodeMass`, and spectral continuity for Deidda–Segala–Putti
(`arXiv:2405.07056`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Spectral Energy Functionals and Mass Derivatives (`Main.tex:607-617, 1189-1193`) -/

section EnergyFunctionals
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
  [Fintype (InternalNode B)] (ω : V → V → ℝ) (p : ℝ)

/-- Spectral energy functional `ℰ_{p,k}(μ, ν) = (λ_{(μ,ν),k})⁻¹ + M_{E,p}(μ) - M_{V,p}(ν)`
with 0-indexed `k : ℕ` (`\eqref{Higher_energy_functions}`, `Main.tex:607-617`). -/
noncomputable def energyFunctional (k : ℕ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) : ℝ :=
  (weightedEigenvalue G B ω μ ν k)⁻¹ + edgeMass G p μ - nodeMass B p ν

lemma energyFunctional_def (k : ℕ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    energyFunctional G B ω p k μ ν =
      (weightedEigenvalue G B ω μ ν k)⁻¹ + edgeMass G p μ - nodeMass B p ν := by rfl

/-- Extended-real spectral energy functional taking `⊤` when `λ_{(μ,ν),k} = 0` and
`edgeMass G p μ - nodeMass B p ν` when `λ_{(μ,ν),k} = ⊤` (`Main.tex:607-617`). -/
noncomputable def energyFunctionalEReal (k : ℕ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    EReal := by
  classical exact if weightedEigenvalueEReal G B ω μ ν k = 0 then ⊤
    else if weightedEigenvalueEReal G B ω μ ν k = ⊤ then
      ((edgeMass G p μ - nodeMass B p ν : ℝ) : EReal)
    else (energyFunctional G B ω p k μ ν : EReal)

lemma energyFunctionalEReal_def (k : ℕ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    energyFunctionalEReal G B ω p k μ ν = by
      classical exact if weightedEigenvalueEReal G B ω μ ν k = 0 then ⊤
        else if weightedEigenvalueEReal G B ω μ ν k = ⊤ then
          ((edgeMass G p μ - nodeMass B p ν : ℝ) : EReal)
        else (energyFunctional G B ω p k μ ν : EReal) := by rfl

lemma energyFunctionalEReal_eq_coe {k : ℕ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (hk : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν))
    (hres : resolventEigenvalue G B ω μ ν k < 1) (hlam : weightedEigenvalue G B ω μ ν k ≠ 0) :
    energyFunctionalEReal G B ω p k μ ν = (energyFunctional G B ω p k μ ν : EReal) := by
  classical
  have hval : weightedEigenvalueEReal G B ω μ ν k = (weightedEigenvalue G B ω μ ν k : EReal) := by
    simp [weightedEigenvalueEReal_def, hk, hres]
  simp [energyFunctionalEReal_def, hval, hlam]

lemma energyFunctionalEReal_eq_top {k : ℕ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (h0 : weightedEigenvalueEReal G B ω μ ν k = 0) :
    energyFunctionalEReal G B ω p k μ ν = ⊤ := by classical simp [energyFunctionalEReal_def, h0]

lemma energyFunctionalEReal_eq_mass_diff {k : ℕ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (htop : weightedEigenvalueEReal G B ω μ ν k = ⊤) :
    energyFunctionalEReal G B ω p k μ ν = ((edgeMass G p μ - nodeMass B p ν : ℝ) : EReal) := by
  classical simp [energyFunctionalEReal_def, htop]

/-- Fixed-`ν` `[p,2]` spectral energy functional `ℒ_{k,E}(μ) = (λ_{(μ,ν),k})⁻¹ + M_{E,p}(μ)`
(`Main.tex:1189-1193`). -/
noncomputable def p2EnergyFunctional (ν : InternalNode B → ℝ) (k : ℕ) (μ : G.edgeSet → ℝ) : ℝ :=
  (weightedEigenvalue G B ω μ ν k)⁻¹ + edgeMass G p μ

lemma p2EnergyFunctional_def (ν : InternalNode B → ℝ) (k : ℕ) (μ : G.edgeSet → ℝ) :
    p2EnergyFunctional G B ω p ν k μ = (weightedEigenvalue G B ω μ ν k)⁻¹ + edgeMass G p μ := by rfl

end EnergyFunctionals

lemma hasFDerivAt_sum_mass {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 < p) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ ((p - 2) / p) * ∑ i : ι, |y i| ^ (p / (p - 2)))
      (∑ i : ι, (|x i| ^ (p / (p - 2) - 2) * x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  refine ((HasFDerivAt.fun_sum fun i _ ↦ (hasDerivAt_abs_rpow (x i)
    ((one_lt_div hp2).mpr (by linarith))).comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).const_mul ((p - 2) / p)).congr_fderiv ?_
  ext h; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : ((p - 2) / p) * (p / (p - 2)) = 1 := by field_simp [(by linarith : p ≠ 0), hp2.ne']
  linear_combination h i * |x i| ^ (p / (p - 2) - 2) * x i * this

/-- Derivative of `|t| ^ (p / (p - 2) - 2) * t` simplified on `t ≥ 0` to `t ^ (2 / (p - 2))`. -/
lemma rpow_mass_deriv_nonneg {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) :
    |t| ^ (p / (p - 2) - 2) * t = t ^ (2 / (p - 2)) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow (div_pos two_pos hp2).ne']
  · rw [abs_of_pos hpos, ← Real.rpow_add_one hpos.ne']; congr 1; field_simp [hp2.ne']; ring

/-- Global Fréchet derivative of `edgeMass G p` for `2 < p`. -/
theorem hasFDerivAt_edgeMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp : 2 < p) (μ : G.edgeSet → ℝ) :
    HasFDerivAt (edgeMass G p) (∑ e : G.edgeSet, (|μ e| ^ (p / (p - 2) - 2) * μ e) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet ↦ ℝ) e) μ :=
  (hasFDerivAt_sum_mass hp μ).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ edgeMass_def G p y)

/-- Global Fréchet derivative of `nodeMass B p` for `2 < p`. -/
theorem hasFDerivAt_nodeMass {V : Type*} [Fintype V] (B : Set V) [Fintype (InternalNode B)]
    {p : ℝ} (hp : 2 < p) (ν : InternalNode B → ℝ) :
    HasFDerivAt (nodeMass B p) (∑ u : InternalNode B, (|ν u| ^ (p / (p - 2) - 2) * ν u) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u) ν :=
  (hasFDerivAt_sum_mass hp ν).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ nodeMass_eq_sum B p y)

/-! ### 2. Nondegenerate Pencil Spectral Continuity and Monotonicity Helpers -/

section SpectralContinuity
variable {V : Type*} (G : SimpleGraph V) (B : Set V)

lemma finrank_nodes [Fintype (InternalNode B)] :
    Module.finrank ℝ (InternalNode B → ℝ) = Fintype.card (InternalNode B) := by
  rw [Module.finrank_pi_fintype]; simp

lemma wellDefinedSubspace_eq_top [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (hker : degenerateKer G B ω μ ν = ⊥) : wellDefinedSubspace G B ω μ ν = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ ↦ (mem_wellDefinedSubspace_iff G B ω μ ν _).mpr fun z hz ↦ by
    rw [show z = 0 from (Submodule.mem_bot ℝ).mp (hker ▸ hz), dotProduct_zero]

lemma ker_bot_of_posDef [Fintype V] [DecidableRel G.Adj] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (hpos : (pencilTotalBilin G B ω μ ν).IsPosDefOn ⊤) : degenerateKer G B ω μ ν = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]; intro z hz; by_contra hne
  have hlt := hpos z Submodule.mem_top hne; have hz' := (mem_degenerateKer_iff G B ω μ ν z).mp hz
  have h1 : weightedGradBilin G B ω μ z z = 0 := by
    rw [weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω, dotProduct]
    exact Finset.sum_eq_zero fun u _ ↦ by rw [hz'.1 u, mul_zero]
  have h2 : weightedNodeBilin B ν z z = 0 := by
    rw [weightedNodeBilin_eq_sum]
    exact Finset.sum_eq_zero fun u _ ↦ by linear_combination z u * hz'.2 u
  rw [pencilTotalBilin_def, h1, h2, add_zero] at hlt; exact hlt.false

private lemma inner_symmMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * y.ofLp j * M i j := by
  rw [PiLp.inner_apply, Finset.sum_comm]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply i j]; ring

private lemma toEucl_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.toEuclideanLin.IsSymmetric := fun x y ↦ by
  rw [inner_symmMat hM, real_inner_comm, inner_symmMat hM, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply i j]; ring

private lemma bilin_sum {X : Type*} [AddCommGroup X] [Module ℝ X] (L : LinearMap.BilinForm ℝ X)
    (hL : L.IsSymm) {n : ℕ} (v : Fin n → X) (a b : Fin n → ℝ) :
    L (∑ i : Fin n, a i • v i) (∑ j : Fin n, b j • v j) =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j * L (v i) (v j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hL.eq (v j) (v i)]; ring

/-- Simultaneous diagonalization of symmetric bilinear forms `(A, B_tot)` on `⊤` when `B_tot` is
positive definite on `InternalNode B → ℝ`. -/
lemma spectral_decomp_top [Fintype (InternalNode B)]
    (A B_tot : LinearMap.BilinForm ℝ (InternalNode B → ℝ))
    (hA : A.IsSymm) (hB : B_tot.IsSymm) (hB_pos : B_tot.IsPosDefOn ⊤) :
    let N := Fintype.card (InternalNode B)
    ∃ (v : Fin N → (InternalNode B → ℝ)) (σ : Fin N → ℝ),
      Monotone σ ∧
      (∀ i j, B_tot (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j, A (v i) (v j) = if i = j then σ i else 0) ∧
      (∀ y, y = ∑ i : Fin N, (B_tot (v i) y) • v i) ∧
      (∀ k : ℕ, (hk : k < N) → A.courantFischer B_tot ⊤ k = σ ⟨k, hk⟩) := by
  classical
  set N := Fintype.card (InternalNode B)
  let b₀ := (Pi.basisFun ℝ (InternalNode B)).reindex (Fintype.equivFin (InternalNode B))
  let M_tot : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ B_tot (b₀ i) (b₀ j)
  have hM_tot : M_tot.IsSymm := Matrix.ext fun i j ↦ by simpa [M_tot] using hB.eq (b₀ j) (b₀ i)
  have hT_tot := toEucl_symm hM_tot
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let u_tot := hT_tot.eigenvectorBasis hn
  have hd_pos : ∀ k : Fin N, 0 < hT_tot.eigenvalues hn k := fun k ↦ by
    have hne : (∑ m : Fin N, (u_tot k).ofLp m • b₀ m) ≠ 0 := fun h0 ↦
      u_tot.orthonormal.ne_zero k (PiLp.ext fun m ↦
        Fintype.linearIndependent_iff.mp b₀.linearIndependent _ h0 m)
    have hpos := hB_pos _ Submodule.mem_top hne; rw [bilin_sum B_tot hB] at hpos
    have hin := inner_symmMat hM_tot (u_tot k) (u_tot k)
    rw [hT_tot.apply_eigenvectorBasis hn k, inner_smul_left,
      orthonormal_iff_ite.mp u_tot.orthonormal k k] at hin
    simp only [M_tot, Matrix.of_apply, ↓reduceIte, mul_one, RCLike.conj_to_real] at hin
    have h1 : hT_tot.eigenvalues hn k =
        ∑ i, ∑ j, (u_tot k).ofLp i * (u_tot k).ofLp j * B_tot (b₀ i) (b₀ j) := hin
    linarith
  let b_wd : Fin N → (InternalNode B → ℝ) :=
    fun k ↦ (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) • ∑ m, (u_tot k).ofLp m • b₀ m
  have hb_orth : ∀ k l, B_tot (b_wd k) (b_wd l) = if k = l then 1 else 0 := fun k l ↦ by
    simp only [b_wd, map_smul, LinearMap.smul_apply, smul_eq_mul, bilin_sum B_tot hB]
    have h1 := inner_symmMat hM_tot (u_tot k) (u_tot l)
    rw [hT_tot.apply_eigenvectorBasis hn k, inner_smul_left,
      orthonormal_iff_ite.mp u_tot.orthonormal k l] at h1
    simp only [M_tot, Matrix.of_apply, RCLike.conj_to_real] at h1; rw [← h1]; split_ifs with hkl
    · subst hkl
      have hp : (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) *
          (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) = (hT_tot.eigenvalues hn k)⁻¹ := by
        rw [← Real.rpow_add (hd_pos k)]; norm_num; exact Real.rpow_neg_one _
      linear_combination (hT_tot.eigenvalues hn k) * hp + mul_inv_cancel₀ (hd_pos k).ne'
    · simp
  let M_A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ A (b_wd i) (b_wd j)
  have hM_A : M_A.IsSymm := Matrix.ext fun i j ↦ by simpa [M_A] using hA.eq (b_wd j) (b_wd i)
  have hT_A := toEucl_symm hM_A; let u_A := hT_A.eigenvectorBasis hn
  let σ : Fin N → ℝ := fun i ↦ hT_A.eigenvalues hn i.rev
  let v : Fin N → (InternalNode B → ℝ) := fun i ↦ ∑ m : Fin N, (u_A i.rev).ofLp m • b_wd m
  have hv_tot : ∀ i j, B_tot (v i) (v j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [v, bilin_sum B_tot hB, hb_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have h1 : ⟪u_A i.rev, u_A j.rev⟫_ℝ = ∑ m, (u_A i.rev).ofLp m * (u_A j.rev).ofLp m := by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [← h1, orthonormal_iff_ite.mp u_A.orthonormal i.rev j.rev]; simp [Fin.rev_inj]
  have hv_A : ∀ i j, A (v i) (v j) = if i = j then σ i else 0 := fun i j ↦ by
    simp only [v, bilin_sum A hA]; have h1 := inner_symmMat hM_A (u_A i.rev) (u_A j.rev)
    rw [hT_A.apply_eigenvectorBasis hn i.rev, inner_smul_left,
      orthonormal_iff_ite.mp u_A.orthonormal i.rev j.rev] at h1
    simp only [M_A, Matrix.of_apply, RCLike.conj_to_real, Fin.rev_inj] at h1
    simpa [σ] using h1.symm
  have hspan : ∀ y, y = ∑ i : Fin N, (B_tot (v i) y) • v i := fun y ↦ by
    have hli := LinearMap.BilinForm.linearIndependent_of_b_orthonormal B_tot hv_tot
    have htop : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_nodes])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (htop ▸ Submodule.mem_top :
      y ∈ Submodule.span ℝ (Set.range v))
    refine hc.symm.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_)
    conv_rhs => rw [← hc, map_sum]
    simp only [map_smul, smul_eq_mul, hv_tot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hσ_mono : Monotone σ := fun _ _ hij ↦ hT_A.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)
  refine ⟨v, σ, hσ_mono, hv_tot, hv_A, hspan, fun k hk ↦ ?_⟩
  refine A.courantFischer_eq_eigenvalue_of_b_orthonormal hB_pos
    (e := fun i : Fin (k + 1) ↦ v ⟨i.1, by omega⟩) (μ := fun i : Fin (k + 1) ↦ σ ⟨i.1, by omega⟩)
    (fun _ _ hij ↦ hσ_mono (show (⟨_, _⟩ : Fin N) ≤ ⟨_, _⟩ from hij))
    (fun i ↦ ⟨Submodule.mem_top, fun y _ ↦ by
      nth_rw 1 [hspan y]; rw [map_sum]; simp only [map_smul, smul_eq_mul, hv_A, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hv_tot ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) fun w _ hwo ↦ ?_
  rw [hspan w]; simp only [bilin_sum A hA, bilin_sum B_tot hB, hv_A, hv_tot, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hmk : m.1 < k
  · have h0 := hwo ⟨m.1, hmk⟩; simp only [Fin.val_castSucc] at h0; simp [h0]
  · simp only [Fin.val_last] at *; nlinarith [hσ_mono (show ⟨k, hk⟩ ≤ m from
      Fin.le_def.mpr (by change k ≤ m.1; omega)), sq_nonneg (B_tot (v m) w)]

/-- Uniform nondegeneracy and Rayleigh quotient stability ball around nondegenerate `(μ₀, ν₀)`. -/
lemma resolvent_ball_unif [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) [Nonempty (InternalNode B)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : (G.edgeSet → ℝ) × (InternalNode B → ℝ), dist q (μ₀, ν₀) < δ →
      (pencilTotalBilin G B ω q.1 q.2).IsPosDefOn ⊤ ∧ degenerateKer G B ω q.1 q.2 = ⊥ ∧
      wellDefinedSubspace G B ω q.1 q.2 = ⊤ ∧ ∀ g : InternalNode B → ℝ, g ≠ 0 →
        |(weightedGradBilin G B ω q.1).rayleighQuotient (pencilTotalBilin G B ω q.1 q.2) g -
          (weightedGradBilin G B ω μ₀).rayleighQuotient (pencilTotalBilin G B ω μ₀ ν₀) g| < ε := by
  classical
  let p₀ := (μ₀, ν₀); let S : Set (InternalNode B → ℝ) := Metric.sphere 0 1
  have hct : ∀ z : V, Continuous (fun g : InternalNode B → ℝ ↦ extendZero B g z) := fun z ↦ by
    by_cases hzb : z ∈ B
    · exact continuous_const.congr fun g ↦ (extendZero_apply_mem g hzb).symm
    · exact (continuous_apply (⟨z, hzb⟩ : InternalNode B)).congr
        fun g ↦ (extendZero_apply_notMem g hzb).symm
  have hcont_A : Continuous (fun p : ((G.edgeSet → ℝ) × (InternalNode B → ℝ)) ×
      (InternalNode B → ℝ) ↦ weightedGradNormSq G B ω p.1.1 p.2) := by
    have hex : ∀ μ g, weightedGradNormSq G B ω μ g = ∑ e : G.edgeSet, μ e * Sym2.lift ⟨fun x y ↦
        ((ω x y + ω y x) / 2) ^ 2 * (extendZero B g y - extendZero B g x) ^ 2,
        fun x y ↦ by dsimp only; rw [add_comm (ω x y)]; ring⟩ e.1 := fun μ g ↦ by
      rw [weightedGradNormSq_def]; refine Finset.sum_congr rfl fun ⟨s, _⟩ _ ↦ ?_
      induction s using Sym2.ind with | _ x y => simp [edgeGradAbs_def, mul_pow, sq_abs]
    simp_rw [hex]; refine continuous_finsetSum _ fun ⟨s, _⟩ _ ↦ ?_
    induction s using Sym2.ind with | _ x y =>
      simp only [Sym2.lift_mk]
      have hx := (hct x).comp (continuous_snd (X := (G.edgeSet → ℝ) × (InternalNode B → ℝ)))
      have hy := (hct y).comp (continuous_snd (X := (G.edgeSet → ℝ) × (InternalNode B → ℝ)))
      fun_prop
  have hcont_B : Continuous (fun p : ((G.edgeSet → ℝ) × (InternalNode B → ℝ)) ×
      (InternalNode B → ℝ) ↦ pencilTotalBilin G B ω p.1.1 p.1.2 p.2 p.2) := by
    simp_rw [pencilTotalBilin_def, weightedGradBilin_self, weightedNodeBilin_self,
      weightedNodeNormSq_eq_sum]
    exact hcont_A.add (continuous_finsetSum _ fun u _ ↦ by fun_prop)
  obtain ⟨u₀⟩ := ‹Nonempty (InternalNode B)›
  obtain ⟨g₀, hg₀, hmin⟩ := (isCompact_sphere (0 : InternalNode B → ℝ) 1).exists_isMinOn
    ⟨Pi.single u₀ 1, by simp [Pi.norm_single]⟩
    (hcont_B.comp ((continuous_const (y := p₀)).prodMk continuous_id)).continuousOn
  have hpos₀ : (pencilTotalBilin G B ω μ₀ ν₀).IsPosDefOn ⊤ :=
    (wellDefinedSubspace_eq_top G B hker₀) ▸ pencilTotalBilin_isPosDefOn G B hω hμ₀ hν₀
  let c₀ := pencilTotalBilin G B ω μ₀ ν₀ g₀ g₀
  have hc₀ : 0 < c₀ := hpos₀ g₀ Submodule.mem_top fun h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hg₀; simp [h0] at h1
  obtain ⟨δ₁, hδ₁, hB_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall p₀ 1).prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      hcont_B.continuousOn) (c₀ / 2) (half_pos hc₀)
  let δ₀ := min (1 / 2) (δ₁ / 2); have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ₁)
  have hB_lb : ∀ q ∈ Metric.closedBall p₀ δ₀, ∀ g ∈ S,
      c₀ / 2 ≤ pencilTotalBilin G B ω q.1 q.2 g g := fun q hq g hg ↦ by
    have hbd := hB_unif (q, g) ⟨Metric.closedBall_subset_closedBall
        ((min_le_left _ _).trans (by norm_num)) hq, hg⟩
      (p₀, g) ⟨Metric.mem_closedBall_self zero_le_one, hg⟩ (by
        rw [Prod.dist_eq, _root_.dist_self, max_eq_left dist_nonneg]
        exact (Metric.mem_closedBall.mp hq).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hδ₁)))
    rw [Real.dist_eq] at hbd
    have hming : c₀ ≤ pencilTotalBilin G B ω μ₀ ν₀ g g := hmin hg
    linarith [(abs_lt.mp hbd).1]
  obtain ⟨δ₂, hδ₂, hR_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall p₀ δ₀).prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      (hcont_A.continuousOn.div hcont_B.continuousOn <| by
        rintro ⟨q, g⟩ ⟨hq, hg⟩
        exact (lt_of_lt_of_le (half_pos hc₀) (hB_lb q hq g hg)).ne')) ε hε
  refine ⟨min δ₀ δ₂, lt_min hδ₀ hδ₂, fun q hq ↦ ?_⟩
  have hq_mem : q ∈ Metric.closedBall p₀ δ₀ := (hq.trans_le (min_le_left _ _)).le
  have hpos_q : (pencilTotalBilin G B ω q.1 q.2).IsPosDefOn ⊤ := fun g _ hgne ↦ by
    have hgn := norm_ne_zero_iff.mpr hgne
    have hsb := hB_lb q hq_mem (‖g‖⁻¹ • g) (by simp [S, norm_smul, inv_mul_cancel₀ hgn])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hsb
    rw [show pencilTotalBilin G B ω q.1 q.2 g g =
        ‖g‖ ^ 2 * (‖g‖⁻¹ * (‖g‖⁻¹ * pencilTotalBilin G B ω q.1 q.2 g g)) by field_simp [hgn]]
    exact mul_pos (sq_pos_of_ne_zero hgn) (lt_of_lt_of_le (half_pos hc₀) hsb)
  refine ⟨hpos_q, ker_bot_of_posDef G B hω hpos_q,
    wellDefinedSubspace_eq_top G B (ker_bot_of_posDef G B hω hpos_q), fun g hgne ↦ ?_⟩
  have hgn := norm_ne_zero_iff.mpr hgne; have hs : ‖g‖⁻¹ • g ∈ S := by simp [S, norm_smul, hgn]
  have hbd := hR_unif (q, ‖g‖⁻¹ • g) ⟨hq_mem, hs⟩ (p₀, ‖g‖⁻¹ • g)
    ⟨Metric.mem_closedBall_self hδ₀.le, hs⟩ (by
      rw [Prod.dist_eq, _root_.dist_self, max_eq_left dist_nonneg]
      exact hq.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hbd
  rw [← (weightedGradBilin G B ω q.1).rayleighQuotient_smul (pencilTotalBilin G B ω q.1 q.2)
      (inv_ne_zero hgn) g,
    ← (weightedGradBilin G B ω μ₀).rayleighQuotient_smul (pencilTotalBilin G B ω μ₀ ν₀)
      (inv_ne_zero hgn) g]
  simpa only [LinearMap.BilinForm.rayleighQuotient_def, weightedGradBilin_self, Pi.div_apply]
    using hbd

lemma abs_sSup_sub_le {α : Type*} {s : Set α} {f g : α → ℝ} {c : ℝ}
    (hne : s.Nonempty) (hf : BddAbove (f '' s)) (hg : BddAbove (g '' s))
    (h : ∀ x ∈ s, |f x - g x| ≤ c) : |sSup (f '' s) - sSup (g '' s)| ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 : ∀ (u v : α → ℝ), BddAbove (v '' s) → (∀ x ∈ s, u x - v x ≤ c) →
      sSup (u '' s) ≤ sSup (v '' s) + c := fun u v hv huv ↦
    csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨x, hx, heq⟩ ↦ heq ▸
      by linarith [huv x hx, le_csSup hv ⟨x, hx, rfl⟩]
  exact abs_sub_le_iff.mpr ⟨by linarith [h1 f g hg fun x hx ↦ (abs_le.mp (h x hx)).2],
    by linarith [h1 g f hf fun x hx ↦ by linarith [(abs_le.mp (h x hx)).1]]⟩

lemma abs_sInf_sub_le {α : Type*} {s : Set α} {f g : α → ℝ} {c : ℝ}
    (hne : s.Nonempty) (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s))
    (h : ∀ x ∈ s, |f x - g x| ≤ c) : |sInf (f '' s) - sInf (g '' s)| ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 : ∀ (u v : α → ℝ), BddBelow (u '' s) → (∀ x ∈ s, u x - v x ≤ c) →
      sInf (u '' s) ≤ sInf (v '' s) + c := fun u v hu huv ↦ by
    suffices hsub : sInf (u '' s) - c ≤ sInf (v '' s) by linarith
    exact le_csInf (⟨v x₀, x₀, hx₀, rfl⟩ : (v '' s).Nonempty) fun _ ⟨x, hx, heq⟩ ↦ heq ▸
      by linarith [huv x hx, csInf_le hu ⟨x, hx, rfl⟩]
  exact abs_sub_le_iff.mpr ⟨by linarith [h1 f g hf fun x hx ↦ (abs_le.mp (h x hx)).2],
    by linarith [h1 g f hg fun x hx ↦ by linarith [(abs_le.mp (h x hx)).1]]⟩

/-- Continuity of `resolventEigenvalue G B ω · · k` at any nondegenerate `(μ₀, ν₀)`. -/
theorem continuousAt_resolventEigenvalue [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) :
    ContinuousAt (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦
      resolventEigenvalue G B ω q.1 q.2 k) (μ₀, ν₀) := by
  have : Nonempty (InternalNode B) := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := resolvent_ball_unif G B hω hμ₀ hν₀ hker₀ (ε := ε / 2) (half_pos hε)
  have hW₀ := wellDefinedSubspace_eq_top G B hker₀
  have hpos₀ : (pencilTotalBilin G B ω μ₀ ν₀).IsPosDefOn ⊤ :=
    hW₀ ▸ pencilTotalBilin_isPosDefOn G B hω hμ₀ hν₀
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩; obtain ⟨hpos_q, _, hW_q, hray⟩ := hball q hq
  let A₀ := weightedGradBilin G B ω μ₀; let B₀ := pencilTotalBilin G B ω μ₀ ν₀
  let A₁ := weightedGradBilin G B ω q.1; let B₁ := pencilTotalBilin G B ω q.1 q.2
  have hsup : ∀ W ∈ {W : Submodule ℝ (InternalNode B → ℝ) |
      W ≤ ⊤ ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1},
      |A₁.subspaceRayleighSup B₁ W - A₀.subspaceRayleighSup B₀ W| ≤ ε / 2 :=
    fun W ⟨_, hFinW, hDimW⟩ ↦ by
      obtain ⟨u, huW, hune⟩ :=
        LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
      simp only [LinearMap.BilinForm.subspaceRayleighSup_def,
        LinearMap.BilinForm.subspaceRayleighSet_def]
      exact abs_sSup_sub_le ⟨u, huW, hune⟩
        (@LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ A₁ B₁ W hFinW
          (hpos_q.mono le_top))
        (@LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ A₀ B₀ W hFinW
          (hpos₀.mono le_top)) fun v ⟨_, hvne⟩ ↦ (hray v hvne).le
  obtain ⟨W_k, hWk⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
    (show k + 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (InternalNode B → ℝ)) by
      rw [finrank_top, finrank_nodes]; exact hk)
  have bdd_cf : ∀ {A B_tot : LinearMap.BilinForm ℝ (InternalNode B → ℝ)}, B_tot.IsPosDefOn ⊤ →
      ∀ c : ℝ, (∀ g, g ≠ 0 → c ≤ A.rayleighQuotient B_tot g) →
      BddBelow (A.courantFischerSet B_tot ⊤ k) := fun {A B_tot} hBt c hge ↦ ⟨c, by
    rintro _ ⟨W, ⟨_, hFinW, _⟩, rfl⟩
    obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos
      (by omega : 0 < Module.finrank ℝ W)
    have hbd := @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ A B_tot W hFinW
      (hBt.mono le_top)
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    exact (hge u hune).trans (le_csSup hbd (by
      rw [LinearMap.BilinForm.subspaceRayleighSet_def]; exact ⟨u, ⟨huW, hune⟩, rfl⟩))⟩
  have hnn₀ : ∀ g, g ≠ 0 → 0 ≤ A₀.rayleighQuotient B₀ g := fun g hg ↦
    div_nonneg (weightedGradBilin_nonneg B ω hμ₀ g) (hpos₀ g Submodule.mem_top hg).le
  have hbdd₀ := bdd_cf hpos₀ 0 hnn₀
  have hbdd₁ := bdd_cf hpos_q (-(ε / 2)) fun g hg ↦ by
    have h1 := (abs_lt.mp (hray g hg)).1; have h2 := hnn₀ g hg
    change -(ε / 2) ≤ A₁.rayleighQuotient B₁ g; linarith
  dsimp only; rw [Real.dist_eq, resolventEigenvalue_def, resolventEigenvalue_def, hW_q, hW₀,
    LinearMap.BilinForm.courantFischer_def, LinearMap.BilinForm.courantFischer_def,
    LinearMap.BilinForm.courantFischerSet_def, LinearMap.BilinForm.courantFischerSet_def]
  exact (abs_sInf_sub_le ⟨W_k, hWk⟩ hbdd₁ hbdd₀ hsup).trans_lt (half_lt_self hε)

/-- Continuity of `weightedEigenvalue G B ω · · k` at any nondegenerate `(μ₀, ν₀)` with
finite `k`-th eigenvalue (`resolventEigenvalue < 1`). -/
theorem continuousAt_weightedEigenvalue [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1) :
    ContinuousAt (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦
      weightedEigenvalue G B ω q.1 q.2 k) (μ₀, ν₀) := by
  have hc := continuousAt_resolventEigenvalue G B hω hμ₀ hν₀ hker₀ hk
  simp_rw [weightedEigenvalue_def]
  exact hc.div (continuousAt_const.sub hc) (sub_ne_zero.mpr hres.ne')

lemma lt_r_of_res_lt [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (hker : degenerateKer G B ω μ ν = ⊥) {k r : ℕ} (hk : k < Fintype.card (InternalNode B))
    (he : ∀ j : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r),
      resolventEigenvalue G B ω μ ν (r + j.1) = 1)
    (hres : resolventEigenvalue G B ω μ ν k < 1) : k < r := by
  by_contra hge; push Not at hge
  have hfin : Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) = Fintype.card (InternalNode B) := by
    rw [wellDefinedSubspace_eq_top G B hker, finrank_top, finrank_nodes]
  have heq := he ⟨k - r, by omega⟩; rw [Nat.add_sub_of_le hge] at heq; linarith

lemma eig_eq_of_ereal [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    (hker : degenerateKer G B ω μ ν = ⊥) {k : ℕ} (hk : k < Fintype.card (InternalNode B)) {lam : ℝ}
    (heq : weightedEigenvalueEReal G B ω μ ν k = (lam : EReal)) :
    weightedEigenvalue G B ω μ ν k = lam := by
  have hk' : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) := by
    rwa [wellDefinedSubspace_eq_top G B hker, finrank_top, finrank_nodes]
  rw [weightedEigenvalueEReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hk' h] at heq
  split_ifs at heq
  · exact EReal.coe_injective heq
  · exact absurd heq (EReal.top_ne_coe lam)

lemma ereal_mono_edge [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ₁ μ₂ : G.edgeSet → ℝ}
    (hμ₁ : IsNonnegEdgeMeasure G μ₁) (hμ₂ : IsNonnegEdgeMeasure G μ₂) (hle : ∀ e, μ₁ e ≤ μ₂ e)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    (hker₁ : degenerateKer G B ω μ₁ ν = ⊥) (hker₂ : degenerateKer G B ω μ₂ ν = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) :
    weightedEigenvalueEReal G B ω μ₁ ν k ≤ weightedEigenvalueEReal G B ω μ₂ ν k := by
  have hW₁ := wellDefinedSubspace_eq_top G B hker₁; have hW₂ := wellDefinedSubspace_eq_top G B hker₂
  rw [weightedEigenvalueEReal_eq_courantFischer G B hω hμ₁ hν
      (by rwa [hW₁, finrank_top, finrank_nodes]),
    weightedEigenvalueEReal_eq_courantFischer G B hω hμ₂ hν
      (by rwa [hW₂, finrank_top, finrank_nodes]), hW₁, hW₂]
  refine le_sInf ?_; rintro _ ⟨W, hW, rfl⟩
  refine sInf_le_of_le ⟨W, hW, rfl⟩ (sSup_le ?_); rintro _ ⟨g, hg, rfl⟩
  refine le_trans ?_ (le_sSup ⟨g, hg, rfl⟩)
  have hg_le : weightedGradNormSq G B ω μ₁ g ≤ weightedGradNormSq G B ω μ₂ g := by
    rw [weightedGradNormSq_def, weightedGradNormSq_def]
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hle e) (sq_nonneg _)
  rw [weightedRayleighEReal_def, weightedRayleighEReal_def]
  by_cases hn : weightedNodeNormSq B ν g = 0
  · simp only [hn, ↓reduceIte]; by_cases hg1 : weightedGradNormSq G B ω μ₁ g = 0
    · simp only [hg1, ↓reduceIte]; split_ifs <;> [exact le_rfl; exact le_top]
    · have hg2 : weightedGradNormSq G B ω μ₂ g ≠ 0 := fun h0 ↦ hg1 <|
        le_antisymm (hg_le.trans_eq h0) (weightedGradNormSq_nonneg B ω hμ₁ g)
      simp [hg1, hg2]
  · simp only [hn, ↓reduceIte, EReal.coe_le_coe_iff, weightedRayleigh_def]
    exact div_le_div_of_nonneg_right hg_le (weightedNodeNormSq_nonneg hν g)

lemma ker_bot_of_edge_ge [Fintype V] [DecidableRel G.Adj] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {μ₀ μ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    {c : ℝ} (hc : 0 < c) (hle : ∀ e, c * μ₀ e ≤ μ e) {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hker : degenerateKer G B ω μ₀ ν = ⊥) :
    degenerateKer G B ω μ ν = ⊥ := by
  classical
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have hpos₀ : (pencilTotalBilin G B ω μ₀ ν).IsPosDefOn ⊤ :=
    (wellDefinedSubspace_eq_top G B hker) ▸ pencilTotalBilin_isPosDefOn G B hω hμ₀ hν
  rw [Submodule.eq_bot_iff]; intro z hz; by_contra hzne
  have hzd := (mem_degenerateKer_iff G B ω μ ν z).mp hz
  have htot₀ : pencilTotalBilin G B ω μ ν z z = 0 := by
    rw [pencilTotalBilin_def, weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
      weightedNodeBilin_eq_sum, dotProduct, Finset.sum_eq_zero fun u _ ↦ by rw [hzd.1 u, mul_zero],
      Finset.sum_eq_zero fun u _ ↦ by linear_combination z u * hzd.2 u, add_zero]
  have hge : min c 1 * pencilTotalBilin G B ω μ₀ ν z z ≤ pencilTotalBilin G B ω μ ν z z := by
    simp only [pencilTotalBilin_def, weightedGradBilin_self, weightedNodeBilin_self]
    have h1 : min c 1 * weightedGradNormSq G B ω μ₀ z ≤ weightedGradNormSq G B ω μ z := by
      rw [weightedGradNormSq_def, weightedGradNormSq_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
          (min_le_left c 1) ((isNonnegEdgeMeasure_iff G μ₀).mp hμ₀ e)).trans (hle e)) (sq_nonneg _)
    linarith [mul_le_of_le_one_left (weightedNodeNormSq_nonneg hν z) (min_le_right c 1)]
  linarith [mul_pos (lt_min hc zero_lt_one) (hpos₀ z Submodule.mem_top hzne)]

lemma eig_smul_edge [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) (hker : degenerateKer G B ω μ ν = ⊥)
    {k : ℕ} (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ ν k < 1)
    {c : ℝ} (hc : 0 < c) :
    weightedEigenvalue G B ω (c • μ) ν k = c * weightedEigenvalue G B ω μ ν k := by
  have hcm : (c • μ : G.edgeSet → ℝ) = fun e ↦ c * μ e := rfl
  have hker_c := ker_bot_of_edge_ge G B hω hμ hc (fun e ↦ le_rfl) hν hker
  have hμc : IsNonnegEdgeMeasure G (c • μ) := (isNonnegEdgeMeasure_iff G _).mpr fun e ↦
    mul_nonneg hc.le ((isNonnegEdgeMeasure_iff G μ).mp hμ e)
  have hW := wellDefinedSubspace_eq_top G B hker
  have hWc : wellDefinedSubspace G B ω (c • μ) ν = ⊤ :=
    wellDefinedSubspace_eq_top G B (by simpa [hcm] using hker_c)
  let eMul : EReal ≃o EReal :=
    { toFun := fun x ↦ (c : EReal) * x
      invFun := fun x ↦ ((c⁻¹ : ℝ) : EReal) * x
      left_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one,
          one_mul]
      right_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one,
          one_mul]
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
        change ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * a) ≤
          ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * b) at hm
        rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne',
          EReal.coe_one, one_mul, one_mul] at hm,
        fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)⟩ }
  have hray_sm : ∀ g, weightedRayleighEReal G B ω (c • μ) ν g =
      eMul (weightedRayleighEReal G B ω μ ν g) := fun g ↦ by
    have hg_sm : weightedGradNormSq G B ω (c • μ) g = c * weightedGradNormSq G B ω μ g := by
      rw [weightedGradNormSq_def, weightedGradNormSq_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, mul_assoc]
    rw [weightedRayleighEReal_def, weightedRayleighEReal_def, hg_sm]; dsimp [eMul]
    by_cases hn : weightedNodeNormSq B ν g = 0
    · simp only [hn, ↓reduceIte]; by_cases hg0 : weightedGradNormSq G B ω μ g = 0
      · simp [hg0]
      · simp [hg0, mul_ne_zero hc.ne' hg0, EReal.coe_mul_top_of_pos hc]
    · simp only [hn, ↓reduceIte, weightedRayleigh_def, ← EReal.coe_mul, mul_div_assoc', hg_sm]
  have hE_eq : weightedEigenvalueEReal G B ω (c • μ) ν k =
      eMul (weightedEigenvalueEReal G B ω μ ν k) := by
    rw [weightedEigenvalueEReal_eq_courantFischer G B hω hμc hν
        (by rw [hWc, finrank_top, finrank_nodes]; exact hk),
      weightedEigenvalueEReal_eq_courantFischer G B hω hμ hν
        (by rw [hW, finrank_top, finrank_nodes]; exact hk), hWc, hW, map_sInf, Set.image_image]
    congr 1; ext _; simp [map_sSup, Set.image_image, hray_sm]
  have hE_val : weightedEigenvalueEReal G B ω μ ν k =
      (weightedEigenvalue G B ω μ ν k : EReal) := by
    have hkW : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) := by
      rwa [hW, finrank_top, finrank_nodes]
    simp [weightedEigenvalueEReal_def, hkW, hres]
  rw [hE_val] at hE_eq
  exact eig_eq_of_ereal G B (by simpa [hcm] using hker_c) hk
    (by simpa [eMul, ← EReal.coe_mul] using hE_eq)

lemma rayleigh_span_le_of_mono [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    {ω : V → V → ℝ} {μ₀ : G.edgeSet → ℝ} {ν₀ : InternalNode B → ℝ} {r m : ℕ}
    {f : Fin r → (InternalNode B → ℝ)}
    (hf_mono : Monotone fun i : Fin r ↦ weightedEigenvalue G B ω μ₀ ν₀ i.1)
    (hf_node : ∀ i j : Fin r, weightedNodeBilin B ν₀ (f i) (f j) = if i = j then 1 else 0)
    (hf_grad : ∀ i j : Fin r, weightedGradBilin G B ω μ₀ (f i) (f j) =
      if i = j then weightedEigenvalue G B ω μ₀ ν₀ i.1 else 0)
    (hmr : m < r) {v : InternalNode B → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun i : Fin (m + 1) ↦ f ⟨i.1, by omega⟩)) (hvne : v ≠ 0) :
    weightedRayleighEReal G B ω μ₀ ν₀ v ≤ (weightedEigenvalue G B ω μ₀ ν₀ m : EReal) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  have hvn : weightedNodeNormSq B ν₀ (∑ i : Fin (m + 1), c i • f ⟨i.1, by omega⟩) =
      ∑ i : Fin (m + 1), c i ^ 2 := by
    rw [← weightedNodeBilin_self]; simp only [map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hf_node]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.ext_iff, Fin.val_ne_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; ring
  have hvg : weightedGradNormSq G B ω μ₀ (∑ i : Fin (m + 1), c i • f ⟨i.1, by omega⟩) =
      ∑ i : Fin (m + 1), c i ^ 2 * weightedEigenvalue G B ω μ₀ ν₀ i.1 := by
    rw [← weightedGradBilin_self]; simp only [map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hf_grad]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.ext_iff, Fin.val_ne_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; ring
  have hn_pos : 0 < weightedNodeNormSq B ν₀ (∑ i : Fin (m + 1), c i • f ⟨i.1, by omega⟩) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by by_contra! hall; apply hvne; simp [hall]
    rw [hvn]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  rw [weightedRayleighEReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_pos.ne'),
    EReal.coe_le_coe_iff, weightedRayleigh_def, div_le_iff₀ hn_pos, hvn, hvg, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    nlinarith [hf_mono (show (⟨i.1, by omega⟩ : Fin r) ≤ ⟨m, hmr⟩ from
      Fin.le_def.mpr (Nat.le_of_lt_succ i.2)), sq_nonneg (c i)]

lemma nodeNormSq_pos_of_eigenpair [Fintype V] [DecidableRel G.Adj] {ω : V → V → ℝ}
    {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    (hker : degenerateKer G B ω μ ν = ⊥) {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) : 0 < weightedNodeNormSq B ν f := by
  refine lt_of_le_of_ne (weightedNodeNormSq_nonneg hν f) fun h0 ↦ hf.ne_zero ?_
  have hnu := mul_eq_zero_of_weightedNodeNormSq_eq_zero hν h0.symm
  exact (Submodule.mem_bot ℝ).mp (hker ▸ (mem_degenerateKer_iff G B ω μ ν f).mpr
    ⟨fun u ↦ by rw [hf.eq u, mul_assoc, hnu u, mul_zero], hnu⟩)

end SpectralContinuity

end Papers.arxiv_2405_07056
