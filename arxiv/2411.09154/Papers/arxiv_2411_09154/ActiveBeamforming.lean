module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.ActiveConvexification
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic

/-!
# Sequential Rank-One Constraint Relaxation, Subproblem $\mathbf{P_{B1-1}}$, and Algorithm 1

Formalization of sequential rank-one constraint relaxation (SROCR), largest Hermitian eigenvalue and
unit eigenvector witnesses, rank-one recovery at $\tau = 1$, convexified active subproblem
$\mathbf{P_{B1-1}}$, and per-step sensing SINR monotonicity of Algorithm 1 from Section III-B of
`arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.srocrMaxEigval`,
  `Papers.arxiv_2411_09154.srocrMaxEigvec`,
  `Papers.arxiv_2411_09154.srocrConstraint`,
  `Papers.arxiv_2411_09154.srocrRatioUpdate`: SROCR spectral quantities and LMI relaxation.
- `Papers.arxiv_2411_09154.rank_eq_one_of_srocr_one`,
  `Papers.arxiv_2411_09154.srocrConstraint_self_of_delta_zero`: exact rank-one recovery at
  $\tau = 1$ and initial feasibility at step size $\delta = 0$.
- `Papers.arxiv_2411_09154.FeasiblePB1Subproblem`,
  `Papers.arxiv_2411_09154.feasiblePB1Sdr_of_feasiblePB1Subproblem`,
  `Papers.arxiv_2411_09154.exists_feasiblePB1Subproblem_self`,
  `Papers.arxiv_2411_09154.alg1Step_sensingSinr_mono`: convexified subproblem $\mathbf{P_{B1-1}}$,
  soundness into $\mathbf{P_{B1}}$ SDR, self-feasibility, and Algorithm 1 SINR monotonicity.

## Source correspondence

- SROCR and subproblem $\mathbf{P_{B1-1}}$, `(22)`–`(24d)` (`\label{wt}`,
  `\label{PA_power}`–`\label{rank_c2_beam}`, `TCCN-double_column.tex:989-1045`), Algorithm 1
  (`\label{alg:pa1}`, `TCCN-double_column.tex:1047-1082`): `srocrMaxEigval`, `srocrMaxEigvec`,
  `srocrConstraint`, `srocrRatioUpdate`, `rank_eq_one_of_srocr_one`, `FeasiblePB1Subproblem`,
  `alg1Step_sensingSinr_mono`.

## Source notes

None in this module.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section SrocrAndSubproblem

variable {N M K I : ℕ}

/-- Largest eigenvalue $\mathbf{e}_{\max}(\mathbf{W})$ of a Hermitian matrix $\mathbf{W}$
(when $N \ge 1$). -/
noncomputable def srocrMaxEigval [NeZero N] (W : Matrix (Fin N) (Fin N) ℂ) (hW : W.IsHermitian) :
    ℝ :=
  hW.eigenvalues₀ ⟨0, Fintype.card_pos_iff.mpr ⟨0⟩⟩

/-- Unit eigenvector $\mathbf{u}_{\max}(\mathbf{W})$ associated with $\mathbf{e}_{\max}(\mathbf{W})$
(when $N \ge 1$). -/
noncomputable def srocrMaxEigvec [NeZero N] (W : Matrix (Fin N) (Fin N) ℂ) (hW : W.IsHermitian) :
    Fin N → ℂ :=
  ⇑(hW.eigenvectorBasis
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
      ⟨0, Fintype.card_pos_iff.mpr ⟨0⟩⟩))

lemma srocrMaxEigval_def [NeZero N] (W : Matrix (Fin N) (Fin N) ℂ) (hW : W.IsHermitian) :
    srocrMaxEigval W hW = hW.eigenvalues₀ ⟨0, Fintype.card_pos_iff.mpr ⟨0⟩⟩ := by
  rfl

lemma srocrMaxEigvec_def [NeZero N] (W : Matrix (Fin N) (Fin N) ℂ) (hW : W.IsHermitian) :
    srocrMaxEigvec W hW =
      ⇑(hW.eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
          ⟨0, Fintype.card_pos_iff.mpr ⟨0⟩⟩)) := by
  rfl

private lemma sum_normSq_eq_star_dotProduct (v : Fin N → ℂ) :
    ((∑ i : Fin N, Complex.normSq (v i) : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_sum]

/-- `srocrMaxEigvec W hW` has unit Euclidean norm. -/
theorem srocrMaxEigvec_normSq [NeZero N] (W : Matrix (Fin N) (Fin N) ℂ) (hW : W.IsHermitian) :
    (∑ n : Fin N, Complex.normSq (srocrMaxEigvec W hW n)) = 1 := by
  rw [srocrMaxEigvec_def]
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  set i0 := e ⟨0, Fintype.card_pos_iff.mpr ⟨0⟩⟩
  have hnorm : (star (⇑(hW.eigenvectorBasis i0)) ⬝ᵥ ⇑(hW.eigenvectorBasis i0)) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hW.eigenvectorBasis.orthonormal.1 i0]
    simp
  rw [← sum_normSq_eq_star_dotProduct, Complex.ofReal_eq_one] at hnorm
  exact hnorm

/-- Rayleigh quotient at `srocrMaxEigvec W hW` equals `srocrMaxEigval W hW`. -/
theorem srocrMaxEigvec_quad_eq [NeZero N] (W : Matrix (Fin N) (Fin N) ℂ) (hW : W.IsHermitian) :
    (star (srocrMaxEigvec W hW) ⬝ᵥ (W *ᵥ srocrMaxEigvec W hW)).re = srocrMaxEigval W hW := by
  rw [srocrMaxEigvec_def, srocrMaxEigval_def]
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  set idx : Fin (Fintype.card (Fin N)) := ⟨0, Fintype.card_pos_iff.mpr ⟨0⟩⟩
  have heq := hW.eigenvalues_eq (e idx)
  have hsymm : e.symm (e idx) = idx := e.symm_apply_apply idx
  simpa [Matrix.IsHermitian.eigenvalues, e, hsymm] using heq.symm

/-- For nonzero positive semidefinite `W`, `0 < (W.trace).re` and `0 < srocrMaxEigval W hW`. -/
theorem trace_pos_and_maxEigval_pos_of_ne_zero [NeZero N] {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (hne : W ≠ 0) :
    0 < (W.trace).re ∧ 0 < srocrMaxEigval W hW.isHermitian := by
  classical
  have hnot : ¬ ∀ i : Fin N, hW.isHermitian.eigenvalues i = 0 := by
    intro hall
    apply hne
    have hD : Matrix.diagonal (RCLike.ofReal ∘ hW.isHermitian.eigenvalues) =
        (0 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    rw [hW.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, hD, Matrix.mul_zero,
      Matrix.zero_mul]
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hle : hW.isHermitian.eigenvalues i ≤ srocrMaxEigval W hW.isHermitian := by
    rw [srocrMaxEigval_def, Matrix.IsHermitian.eigenvalues]
    exact hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have hpos_eig : 0 < srocrMaxEigval W hW.isHermitian :=
    lt_of_lt_of_le (lt_of_le_of_ne (hW.eigenvalues_nonneg i) (Ne.symm hi)) hle
  have hle_tr : srocrMaxEigval W hW.isHermitian ≤ (W.trace).re := by
    rw [srocrMaxEigval_def]
    exact PaperLib.Matrix.PosSemidef.eigenvalues₀_zero_le_re_trace hW
  exact ⟨lt_of_lt_of_le hpos_eig hle_tr, hpos_eig⟩

/-- SROCR rank-one recovery theorem: if `W.PosSemidef`, `W ≠ 0`, and there is a unit vector `u`
with `(W.trace).re ≤ (star u ⬝ᵥ (W *ᵥ u)).re`, then `W.rank = 1`. -/
theorem rank_eq_one_of_srocr_one {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef)
    (hne : W ≠ 0) {u : Fin N → ℂ} (hu : (∑ n : Fin N, Complex.normSq (u n)) = 1)
    (hquad : (W.trace).re ≤ (star u ⬝ᵥ (W *ᵥ u)).re) :
    W.rank = 1 := by
  classical
  let U : Matrix (Fin N) (Fin N) ℂ := hW.isHermitian.eigenvectorUnitary
  let lam : Fin N → ℝ := hW.isHermitian.eigenvalues
  let y : Fin N → ℂ := Uᴴ *ᵥ u
  have hW_eq : W = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hW.isHermitian.spectral_theorem
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hW.isHermitian.eigenvectorUnitary
  have hy_norm : (∑ i : Fin N, Complex.normSq (y i)) = 1 := by
    have h2 : star y ⬝ᵥ y = star u ⬝ᵥ u := by
      rw [show y = Uᴴ *ᵥ u from rfl, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    have hsum_y : ((∑ i : Fin N, Complex.normSq (y i) : ℝ) : ℂ) = 1 := by
      rw [sum_normSq_eq_star_dotProduct, h2, ← sum_normSq_eq_star_dotProduct, hu,
        Complex.ofReal_one]
    exact Complex.ofReal_injective hsum_y
  have hquad_eq : (star u ⬝ᵥ (W *ᵥ u)).re = ∑ i : Fin N, lam i * Complex.normSq (y i) := by
    have hq1 : star u ⬝ᵥ (W *ᵥ u) =
        star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ lam) *ᵥ y) := by
      rw [hW_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      congr 1
      ext j
      simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hq1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Pi.star_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam : (RCLike.ofReal (lam i) : ℂ) = (lam i : ℂ) := rfl
    rw [hlam, show star (y i) * ((lam i : ℂ) * y i) = (lam i : ℂ) * (y i * star (y i)) by ring,
      RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htr_eq : (W.trace).re = ∑ i : Fin N, lam i := by
    rw [hW.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [lam]
  have hy_le_one : ∀ i : Fin N, Complex.normSq (y i) ≤ 1 := fun i ↦ by
    rw [← hy_norm]
    exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hterm_le : ∀ i : Fin N, lam i * Complex.normSq (y i) ≤ lam i := fun i ↦
    mul_le_of_le_one_right (hW.eigenvalues_nonneg i) (hy_le_one i)
  have hterm_eq : ∀ i : Fin N, lam i * Complex.normSq (y i) = lam i := by
    have hsum_eq : (∑ i : Fin N, lam i * Complex.normSq (y i)) = ∑ i : Fin N, lam i :=
      le_antisymm (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by linarith)
    intro i
    by_contra hne_i
    have hlt : lam i * Complex.normSq (y i) < lam i := lt_of_le_of_ne (hterm_le i) hne_i
    have hstrict := Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have hatmost : ∀ i j : Fin N, lam i ≠ 0 → lam j ≠ 0 → i = j := by
    intro i j hi hj
    by_contra hij
    have hyi : Complex.normSq (y i) = 1 :=
      mul_left_cancel₀ hi (by rw [hterm_eq i, mul_one])
    have hyj : Complex.normSq (y j) = 1 :=
      mul_left_cancel₀ hj (by rw [hterm_eq j, mul_one])
    have hpair : Complex.normSq (y i) + Complex.normSq (y j) ≤
        ∑ k : Fin N, Complex.normSq (y k) :=
      Finset.add_le_sum (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
        (Finset.mem_univ j) hij
    linarith
  have hr1 : W.rank ≤ 1 := by
    rw [hW.isHermitian.rank_eq_card_non_zero_eigs]
    exact Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ Subtype.ext (hatmost i j hi hj)⟩
  obtain ⟨w, hW_vec⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hW hr1
  have hw_ne : w ≠ 0 := by
    intro hw
    rw [hw] at hW_vec
    apply hne
    rw [hW_vec]
    ext i j
    simp
  rw [hW_vec]
  exact rank_vecMulVec_self_star_eq_one hw_ne

/-- SROCR linear matrix inequality constraint:
$\tau \mathrm{Tr}(\mathbf{W})_{\mathrm{re}} \le \Re(\mathbf{u}^H \mathbf{W} \mathbf{u})$. -/
def srocrConstraint (u : Fin N → ℂ) (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  τ * (W.trace).re ≤ (star u ⬝ᵥ (W *ᵥ u)).re

lemma srocrConstraint_def (u : Fin N → ℂ) (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) :
    srocrConstraint u τ W = (τ * (W.trace).re ≤ (star u ⬝ᵥ (W *ᵥ u)).re) := by
  rfl

@[simp, grind =] lemma srocrConstraint_iff {u : Fin N → ℂ} {τ : ℝ}
    {W : Matrix (Fin N) (Fin N) ℂ} :
    srocrConstraint u τ W ↔ τ * (W.trace).re ≤ (star u ⬝ᵥ (W *ᵥ u)).re := by
  rfl

/-- SROCR relaxation parameter update:
$\tau^{(l+1)} = \min(1, e_{\max} / \mathrm{Tr}(\mathbf{W}) + \delta)$. -/
noncomputable def srocrRatioUpdate (eigMax trW δ : ℝ) : ℝ :=
  min 1 (eigMax / trW + δ)

lemma srocrRatioUpdate_def (eigMax trW δ : ℝ) :
    srocrRatioUpdate eigMax trW δ = min 1 (eigMax / trW + δ) := by
  rfl

/-- When $\delta = 0$ and $W \neq 0$ is positive semidefinite, `srocrRatioUpdate eigMax trW 0 =
eigMax / trW`, so the current iterate satisfies `srocrConstraint` with equality. -/
theorem srocrConstraint_self_of_delta_zero [NeZero N] {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (hne : W ≠ 0) :
    let u := srocrMaxEigvec W hW.isHermitian
    let τ := srocrRatioUpdate (srocrMaxEigval W hW.isHermitian) (W.trace).re 0
    srocrConstraint u τ W := by
  intro u τ
  rw [srocrConstraint_iff]
  obtain ⟨htr_pos, _⟩ := trace_pos_and_maxEigval_pos_of_ne_zero hW hne
  have hle1 : srocrMaxEigval W hW.isHermitian / (W.trace).re ≤ 1 := by
    rw [div_le_one htr_pos, srocrMaxEigval_def]
    exact PaperLib.Matrix.PosSemidef.eigenvalues₀_zero_le_re_trace hW
  have hτ : τ = srocrMaxEigval W hW.isHermitian / (W.trace).re := by
    simp [τ, srocrRatioUpdate_def, hle1]
  rw [hτ, div_mul_cancel₀ _ htr_pos.ne', srocrMaxEigvec_quad_eq]

/-- Feasibility predicate for the convexified active subproblem $\mathbf{P_{B1-1}}$ (with
$\mathbf{W}_0 = 0$) parameterized by expansion point `(sdr0, a0, b0)`, eigenvectors `(uC, uP)`,
and SROCR levels `(τC, τP)`. -/
def FeasiblePB1Subproblem (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr0 : SdrPrecoders N K) (a0 b0 : Fin K → ℝ)
    (uC : Fin N → ℂ) (uP : Fin K → Fin N → ℂ) (τC : ℝ) (τP : Fin K → ℝ)
    (sdr : SdrPrecoders N K) (a b : Fin K → ℝ) : Prop :=
  sdr.w0 = 0 ∧
    sdr.totalPower ≤ net.pMax ∧
    sdr.IsPsd ∧
    (∀ k : Fin K, 0 ≤ sdr.c k) ∧
    (∀ k : Fin K,
      let Hk := gtChannelOuter net Φ k
      let Tc := ((Hk * sdr.wC).trace).re
      let Tp := ∑ i : Fin K, ((Hk * sdr.wP i).trace).re
      let Tpk := ((Hk * sdr.wP k).trace).re
      let TpNotk := ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re
      let ρk := 1 / net.sigmaSq k
      slackCommonNumCond ρk Tc Tp (a k) ∧
        taylorCommonDenCond ρk Tp (∑ j : Fin K, sdr.c j) (a k) (a0 k) (∑ j : Fin K, sdr0.c j) ∧
        slackPrivateNumCond ρk Tpk TpNotk (b k) ∧
        taylorPrivateDenCond ρk TpNotk (net.rateTh k) (sdr.c k) (b k) (b0 k) (sdr0.c k)) ∧
    srocrConstraint uC τC sdr.wC ∧
    (∀ k : Fin K, srocrConstraint (uP k) (τP k) (sdr.wP k))

lemma feasiblePB1Subproblem_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr0 : SdrPrecoders N K) (a0 b0 : Fin K → ℝ)
    (uC : Fin N → ℂ) (uP : Fin K → Fin N → ℂ) (τC : ℝ) (τP : Fin K → ℝ)
    (sdr : SdrPrecoders N K) (a b : Fin K → ℝ) :
    FeasiblePB1Subproblem net Φ sdr0 a0 b0 uC uP τC τP sdr a b =
      (sdr.w0 = 0 ∧
        sdr.totalPower ≤ net.pMax ∧
        sdr.IsPsd ∧
        (∀ k : Fin K, 0 ≤ sdr.c k) ∧
        (∀ k : Fin K,
          let Hk := gtChannelOuter net Φ k
          let Tc := ((Hk * sdr.wC).trace).re
          let Tp := ∑ i : Fin K, ((Hk * sdr.wP i).trace).re
          let Tpk := ((Hk * sdr.wP k).trace).re
          let TpNotk := ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re
          let ρk := 1 / net.sigmaSq k
          slackCommonNumCond ρk Tc Tp (a k) ∧
            taylorCommonDenCond ρk Tp (∑ j : Fin K, sdr.c j) (a k) (a0 k) (∑ j : Fin K, sdr0.c j) ∧
            slackPrivateNumCond ρk Tpk TpNotk (b k) ∧
            taylorPrivateDenCond ρk TpNotk (net.rateTh k) (sdr.c k) (b k) (b0 k) (sdr0.c k)) ∧
        srocrConstraint uC τC sdr.wC ∧
        (∀ k : Fin K, srocrConstraint (uP k) (τP k) (sdr.wP k))) := by
  rfl

/-- Any feasible solution `(sdr, a, b)` of $\mathbf{P_{B1-1}}$ is feasible for the SDR active
subproblem $\mathbf{P_{B1}}$ (with $\mathbf{W}_0 = 0$). -/
theorem feasiblePB1Sdr_of_feasiblePB1Subproblem (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (hσ : ∀ k : Fin K, 0 < net.sigmaSq k)
    {sdr0 : SdrPrecoders N K} {a0 b0 : Fin K → ℝ}
    {uC : Fin N → ℂ} {uP : Fin K → Fin N → ℂ} {τC : ℝ} {τP : Fin K → ℝ}
    {sdr : SdrPrecoders N K} {a b : Fin K → ℝ}
    (hsub : FeasiblePB1Subproblem net Φ sdr0 a0 b0 uC uP τC τP sdr a b) :
    FeasiblePB1Sdr net Φ sdr := by
  rw [feasiblePB1Subproblem_def] at hsub
  rcases hsub with ⟨hw0, hp, hpsd, hc0, hr, _, _⟩
  have hpsd' := hpsd
  rw [SdrPrecoders.isPsd_iff] at hpsd'
  rw [feasiblePB1Sdr_iff]
  refine ⟨hp, hpsd, ?_, ?_, hc0⟩
  · intro k
    rcases hr k with ⟨hcn, hcd_tay, _, _⟩
    have hcd := slackCommonDenCond_of_taylorCommonDenCond hcd_tay
    have hTc : 0 ≤ ((gtChannelOuter net Φ k * sdr.wC).trace).re :=
      trace_gtChannelOuter_mul_nonneg net Φ k hpsd'.1
    have hTp : 0 ≤ ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re :=
      Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 i)
    have hex : (∑ j : Fin K, sdr.c j) ≤
        Real.logb 2 (1 + ((gtChannelOuter net Φ k * sdr.wC).trace).re /
          ((∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + net.sigmaSq k)) :=
      (exists_slackCommon_iff (hσ k) hTc hTp).mpr ⟨a k, hcn, hcd⟩
    simpa [sdrCommonRate_def, hw0] using hex
  · intro k
    rcases hr k with ⟨_, _, hpn, hpd_tay⟩
    have hpd := slackPrivateDenCond_of_taylorPrivateDenCond hpd_tay
    have hTpk : 0 ≤ ((gtChannelOuter net Φ k * sdr.wP k).trace).re :=
      trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 k)
    have hTpNotk : 0 ≤ ∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re :=
      Finset.sum_nonneg fun j _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 j)
    have hex : net.rateTh k ≤ sdr.c k +
        Real.logb 2 (1 + ((gtChannelOuter net Φ k * sdr.wP k).trace).re /
          ((∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) +
            net.sigmaSq k)) :=
      (exists_slackPrivate_iff (hσ k) hTpk hTpNotk).mpr ⟨b k, hpn, hpd⟩
    simpa [sdrPrivateRate_def, hw0] using hex

/-- Starting from any nonzero SDR-feasible iterate `sdr0` with `sdr0.w0 = 0`, choosing tight slack
variables `a0, b0` and SROCR step size `δ = 0` makes `(sdr0, a0, b0)` itself feasible for
$\mathbf{P_{B1-1}}$. -/
theorem exists_feasiblePB1Subproblem_self [NeZero N] (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (hσ : ∀ k : Fin K, 0 < net.sigmaSq k)
    {sdr0 : SdrPrecoders N K} (hsdr0 : FeasiblePB1Sdr net Φ sdr0) (hw0 : sdr0.w0 = 0)
    (hCne : sdr0.wC ≠ 0) (hPne : ∀ k : Fin K, sdr0.wP k ≠ 0) :
    ∃ a0 b0 : Fin K → ℝ,
      let hpsd := (feasiblePB1Sdr_iff.mp hsdr0).2.1
      let hC := (SdrPrecoders.isPsd_iff.mp hpsd).1.isHermitian
      let hP := fun k ↦ ((SdrPrecoders.isPsd_iff.mp hpsd).2.1 k).isHermitian
      let uC := srocrMaxEigvec sdr0.wC hC
      let uP := fun k ↦ srocrMaxEigvec (sdr0.wP k) (hP k)
      let τC := srocrRatioUpdate (srocrMaxEigval sdr0.wC hC) (sdr0.wC.trace).re 0
      let τP := fun k ↦ srocrRatioUpdate (srocrMaxEigval (sdr0.wP k) (hP k))
        ((sdr0.wP k).trace).re 0
      FeasiblePB1Subproblem net Φ sdr0 a0 b0 uC uP τC τP sdr0 a0 b0 := by
  have hsdr0' := feasiblePB1Sdr_iff.mp hsdr0
  rcases hsdr0' with ⟨hp, hpsd, hrc, hrp, hc0⟩
  have hpsd' := SdrPrecoders.isPsd_iff.mp hpsd
  have ha_ex : ∀ k : Fin K, ∃ ak : ℝ,
      let Hk := gtChannelOuter net Φ k
      let Tc := ((Hk * sdr0.wC).trace).re
      let Tp := ∑ i : Fin K, ((Hk * sdr0.wP i).trace).re
      slackCommonNumCond (1 / net.sigmaSq k) Tc Tp ak ∧
        slackCommonDenCond (1 / net.sigmaSq k) Tp (∑ j : Fin K, sdr0.c j) ak := by
    intro k
    have hTc := trace_gtChannelOuter_mul_nonneg net Φ k hpsd'.1
    have hTp : 0 ≤ ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr0.wP i).trace).re :=
      Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 i)
    rw [← exists_slackCommon_iff (hσ k) hTc hTp]
    simpa [sdrCommonRate_def, hw0] using hrc k
  have hb_ex : ∀ k : Fin K, ∃ bk : ℝ,
      let Hk := gtChannelOuter net Φ k
      let Tpk := ((Hk * sdr0.wP k).trace).re
      let TpNotk := ∑ j ∈ Finset.univ.erase k, ((Hk * sdr0.wP j).trace).re
      slackPrivateNumCond (1 / net.sigmaSq k) Tpk TpNotk bk ∧
        slackPrivateDenCond (1 / net.sigmaSq k) TpNotk (net.rateTh k) (sdr0.c k) bk := by
    intro k
    have hTpk := trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 k)
    have hTpNotk : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        ((gtChannelOuter net Φ k * sdr0.wP j).trace).re :=
      Finset.sum_nonneg fun j _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 j)
    rw [← exists_slackPrivate_iff (hσ k) hTpk hTpNotk]
    simpa [sdrPrivateRate_def, hw0] using hrp k
  choose a0 ha0 using ha_ex
  choose b0 hb0 using hb_ex
  refine ⟨a0, b0, ?_⟩
  rw [feasiblePB1Subproblem_def]
  refine ⟨hw0, hp, hpsd, hc0, fun k ↦ ?_,
    srocrConstraint_self_of_delta_zero hpsd'.1 hCne,
    fun k ↦ srocrConstraint_self_of_delta_zero (hpsd'.2.1 k) (hPne k)⟩
  simp only [taylorCommonDenCond_self, taylorPrivateDenCond_self]
  exact ⟨(ha0 k).1, (ha0 k).2, (hb0 k).1, (hb0 k).2⟩

/-- Active beamforming per-step SINR monotonicity: if `sdrNext` satisfies
`dinkelbachObj net Φ ω sdrNext.transmitCov ≤ dinkelbachObj net Φ ω sdrPrev.transmitCov` at
$\omega = \gamma_{\mathrm{bs}}(\mathbf{Q}_{\mathrm{prev}})$ (which holds whenever `sdrNext`
minimizes the Dinkelbach objective over a feasible set containing `sdrPrev`), then
$\gamma_{\mathrm{bs}}(\mathbf{Q}_{\mathrm{prev}}) \le
\gamma_{\mathrm{bs}}(\mathbf{Q}_{\mathrm{next}})$. -/
theorem alg1Step_sensingSinr_mono (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    {sdrPrev sdrNext : SdrPrecoders N K}
    (hPrev : sdrPrev.IsPsd) (hNext : sdrNext.IsPsd)
    (hobj : dinkelbachObj net Φ (sensingSinrCov net Φ sdrPrev.transmitCov) sdrNext.transmitCov ≤
      dinkelbachObj net Φ (sensingSinrCov net Φ sdrPrev.transmitCov) sdrPrev.transmitCov) :
    sensingSinrCov net Φ sdrPrev.transmitCov ≤ sensingSinrCov net Φ sdrNext.transmitCov := by
  rw [dinkelbachObj_self net Φ hPrev.posSemidef_transmitCov hN hσ] at hobj
  exact sensingSinrCov_ge_of_dinkelbachObj_nonpos net Φ hNext.posSemidef_transmitCov hN hσ hobj

end SrocrAndSubproblem

end Papers.arxiv_2411_09154
