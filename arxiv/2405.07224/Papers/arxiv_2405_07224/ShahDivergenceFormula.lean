module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07224.ShahDivergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Shahshahani Divergence Formula and Euclidean Projection Contrast

This module computes the exact Shahshahani divergence of the effective replicator field
(`th:shah-divergence-repfield-result`, `prop:equivalent-divergence-expressions`), proves the
non-multilinear Jacobian invariance identity (`App-Incompressible.tex:97-109`), and verifies that
Euclidean projection dynamics are always divergence-free in Euclidean coordinates
(`App-Incompressible.tex:349-363`).

## Main declarations

- `Papers.arxiv_2405_07224.fderiv_effRepField_diag_sum`: metric-independent divergence term
  (`eq:divergence-metric-independent`).
- `Papers.arxiv_2405_07224.nonmultilinear_jacobian_identity`: non-multilinear extension of the
  divergence Jacobian identity (`App-Incompressible.tex:97-109`).
- `Papers.arxiv_2405_07224.shahDiv_effRepField_eq`: Proposition
  `th:shah-divergence-repfield-result` (`eq:shah-divergence-repfield-result`).
- `Papers.arxiv_2405_07224.neg_shahDiv_effRepField_eq_barycenter`: Lemma
  `prop:equivalent-divergence-expressions`.
- `Papers.arxiv_2405_07224.projField`, `Papers.arxiv_2405_07224.effProjField`,
  `Papers.arxiv_2405_07224.euclideanDiv_effProjField_eq_zero`: Euclidean projection contrast.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

section ShahshahaniDivergenceFormula

private theorem iotaZeroBasisVec_eq {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (i : ι) (μ : EffAction A a₀ i) :
    iotaZeroBasisVec a₀ i μ =
      Pi.single i ((Pi.single μ.1 (1 : ℝ) : A i → ℝ) - Pi.single (a₀ i) (1 : ℝ)) :=
  rfl

/-- Metric-independent derivative of `effRepField u a₀` (`eq:divergence-metric-independent`):
since `effPayoffField u a₀` does not depend on player `i`'s own strategy (Lemma B.3),
`∑ μ, ∂_{xe_{i,μ}} effRepField_{i,μ}(xe) = ∑ a, (v_{i,a}(x) - u_i(x))`. -/
theorem fderiv_effRepField_diag_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i : ι) :
    ∑ μ : EffAction A a₀ i,
      fderiv ℝ (fun w : EffAction A a₀ i → ℝ ↦ effRepField u a₀ (Function.update xe i w) i μ)
        (xe i) (Pi.single μ 1) =
      ∑ a : A i,
        (payoffField u (iotaZero a₀ xe) i a -
          GameTheory.multilinearPayoff u i (iotaZero a₀ xe)) := by
  let x := iotaZero a₀ xe
  let ve : EffAction A a₀ i → ℝ := effPayoffField u a₀ xe i
  let mbar : ℝ := ∑ ν : EffAction A a₀ i, xe i ν * ve ν
  have heq (μ : EffAction A a₀ i) :
      (fun w : EffAction A a₀ i → ℝ ↦ effRepField u a₀ (Function.update xe i w) i μ) =
        fun w ↦ w μ * (ve μ - ∑ ν : EffAction A a₀ i, w ν * ve ν) := by
    ext w
    simp only [effRepField_apply, effPayoffField_update_self, Function.update_self, ve]
  have hderiv (μ : EffAction A a₀ i) :
      fderiv ℝ (fun w : EffAction A a₀ i → ℝ ↦ effRepField u a₀ (Function.update xe i w) i μ)
          (xe i) (Pi.single μ 1) =
        ve μ - mbar - xe i μ * ve μ := by
    rw [heq μ]
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ
    let s : (EffAction A a₀ i → ℝ) → ℝ := fun w ↦ ve μ - ∑ ν : EffAction A a₀ i, w ν * ve ν
    let ds : (EffAction A a₀ i → ℝ) →L[ℝ] ℝ :=
      -∑ ν : EffAction A a₀ i, ve ν •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ν
    have hds : HasFDerivAt s ds (xe i) := by
      have hs_eq : s = fun w ↦ ve μ - ∑ ν, ve ν * w ν := by
        ext w; simp only [s]; congr 1; exact Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
      rw [hs_eq]
      have hlin : HasFDerivAt (fun w : EffAction A a₀ i → ℝ ↦ ∑ ν, ve ν * w ν)
          (∑ ν : EffAction A a₀ i, ve ν •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ν) (xe i) := by
        refine HasFDerivAt.fun_sum fun ν _ ↦ ?_
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ)
          ν).hasFDerivAt.const_mul (ve ν)).congr_fderiv (by ext z; simp [smul_eq_mul])
      exact ((hasFDerivAt_const (ve μ) (xe i)).sub hlin).congr_fderiv (by simp [ds])
    have hprod := (p.hasFDerivAt (x := xe i)).fun_mul hds
    change HasFDerivAt (fun w ↦ w μ * (ve μ - ∑ ν, w ν * ve ν)) _ (xe i) at hprod
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, p, s, ds, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, ite_true, neg_apply, sum_apply]
    have hsum_ite : (∑ ν : EffAction A a₀ i, ve ν * if ν = μ then (1 : ℝ) else 0) = ve μ := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hνμ; simp [hνμ]
      · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
    simp only [mul_neg, hsum_ite]
    ring
  simp_rw [hderiv]
  have hsum : (∑ μ : EffAction A a₀ i, (ve μ - mbar - xe i μ * ve μ)) =
      (∑ μ : EffAction A a₀ i, ve μ) -
        ((Fintype.card (EffAction A a₀ i) : ℝ) + 1) * mbar := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  have hsplit : (∑ a : A i, (payoffField u x i a - GameTheory.multilinearPayoff u i x)) =
      (payoffField u x i (a₀ i) - GameTheory.multilinearPayoff u i x) +
        ∑ μ : EffAction A a₀ i,
          (payoffField u x i μ.1 - GameTheory.multilinearPayoff u i x) :=
    sum_eq_base_add_sum_eff a₀ i _
  have hmbar : mbar = GameTheory.multilinearPayoff u i x - payoffField u x i (a₀ i) := by
    have hmult : GameTheory.multilinearPayoff u i x = ∑ a : A i, x i a * payoffField u x i a :=
      multilinearPayoff_eq_sum_payoffField u x i
    rw [hmult, sum_eq_base_add_sum_eff a₀ i (fun a ↦ x i a * payoffField u x i a)]
    simp only [x, mbar, ve, effPayoffField_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, iotaZero_apply_base, iotaZero_apply_eff]
    ring
  have hcard : (Fintype.card (A i) : ℝ) = (Fintype.card (EffAction A a₀ i) : ℝ) + 1 := by
    have h1 : Fintype.card (A i) = Fintype.card (EffAction A a₀ i) + 1 := by
      have heq := Fintype.card_congr (Equiv.sumCompl (fun a : A i ↦ a = a₀ i))
      have hsub_card : Fintype.card {a : A i // a = a₀ i} = 1 :=
        Fintype.card_unique
      have hnot_card : Fintype.card {a : A i // ¬a = a₀ i} = Fintype.card (EffAction A a₀ i) :=
        rfl
      rw [Fintype.card_sum, hsub_card, hnot_card, add_comm] at heq
      exact heq.symm
    exact_mod_cast h1
  rw [hsplit]
  have heff_sum : (∑ μ : EffAction A a₀ i,
        (payoffField u x i μ.1 - GameTheory.multilinearPayoff u i x)) =
      (∑ μ : EffAction A a₀ i, ve μ) -
        (Fintype.card (EffAction A a₀ i) : ℝ) *
          (GameTheory.multilinearPayoff u i x - payoffField u x i (a₀ i)) := by
    simp only [ve, effPayoffField_apply, x]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [heff_sum, hmbar]
  ring

/-- Non-multilinear extension of the metric-independent Jacobian identity
(`App-Incompressible.tex:97-109`): for any differentiable field `v : Weights ι A → Weights ι A`
and effective projection `ve xe i μ := v (iotaZero a₀ xe) i μ.1 - v (iotaZero a₀ xe) i (a₀ i)`,
the divergence Jacobian term
`∑ μ, xe_{i,μ} ∂_μ ve_{i,μ} - ∑ μ ν, xe_{i,μ} xe_{i,ν} ∂_μ ve_{i,ν}`
agrees with `∑ a, x_{i,a} ∂_a v_{i,a} - ∑ a b, x_{i,a} x_{i,b} ∂_a v_{i,b}`. -/
theorem nonmultilinear_jacobian_identity {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (v : Weights ι A → Weights ι A) (hv : Differentiable ℝ v) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i : ι) :
    let x := iotaZero a₀ xe
    let ve : EffWeights A a₀ → EffWeights A a₀ :=
      fun ye j ν ↦ v (iotaZero a₀ ye) j ν.1 - v (iotaZero a₀ ye) j (a₀ j)
    let B : EffAction A a₀ i → EffAction A a₀ i → ℝ :=
      fun ν μ ↦ fderiv ℝ (fun w ↦ ve (Function.update xe i w) i ν) (xe i) (Pi.single μ 1)
    let D : A i → A i → ℝ :=
      fun b a ↦ fderiv ℝ (fun w ↦ v (Function.update x i w) i b) (x i) (Pi.single a 1)
    (∑ μ : EffAction A a₀ i, xe i μ * B μ μ) -
        ∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i, xe i μ * xe i ν * B ν μ =
      (∑ a : A i, x i a * D a a) - ∑ a : A i, ∑ b : A i, x i a * x i b * D b a := by
  let _ := Fintype.ofFinite ι
  intro x ve B D
  have hv_comp (b : A i) : DifferentiableAt ℝ (fun y : Weights ι A ↦ v y i b) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) i)).differentiableAt.comp x
      (hv x)
  have hB_eq (ν μ : EffAction A a₀ i) :
      B ν μ = D ν.1 μ.1 - D (a₀ i) μ.1 - D ν.1 (a₀ i) + D (a₀ i) (a₀ i) := by
    have hv_diff (b : A i) :
        HasFDerivAt (fun ye : EffWeights A a₀ ↦ v (iotaZero a₀ ye) i b)
          ((fderiv ℝ (fun y ↦ v y i b) x).comp (iotaZeroCLM a₀)) xe := by
      simpa only [Function.comp_def] using
        HasFDerivAt.comp xe (hv_comp b).hasFDerivAt (hasFDerivAt_iotaZero a₀ xe)
    have hB_fd : fderiv ℝ (fun w ↦ ve (Function.update xe i w) i ν) (xe i) (Pi.single μ 1) =
        fderiv ℝ (fun ye ↦ ve ye i ν) xe (effBasisVec a₀ i μ) := by
      have hpath : HasDerivAt (fun t : ℝ ↦ Function.update xe i (xe i + t • Pi.single μ 1))
          (effBasisVec a₀ i μ) 0 := by
        have hp : (fun t : ℝ ↦ Function.update xe i (xe i + t • Pi.single μ 1)) =
            fun t ↦ xe + t • effBasisVec a₀ i μ := by
          ext t j ρ
          by_cases hji : j = i
          · subst hji; simp [effBasisVec_apply]
          · simp [effBasisVec_apply, hji]
        rw [hp]
        have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (effBasisVec a₀ i μ)).const_add xe
        rw [one_smul] at hd
        exact hd
      have hve_diff : DifferentiableAt ℝ (fun ye ↦ ve ye i ν) xe :=
        (hv_diff ν.1).differentiableAt.sub (hv_diff (a₀ i)).differentiableAt
      have hupd_eq : Function.update xe i (xe i + (0 : ℝ) • Pi.single μ 1) = xe := by simp
      have hve' : HasFDerivAt (fun ye ↦ ve ye i ν) (fderiv ℝ (fun ye ↦ ve ye i ν) xe)
          (Function.update xe i (xe i + (0 : ℝ) • Pi.single μ 1)) := by
        rw [hupd_eq]; exact hve_diff.hasFDerivAt
      have h1 := hve'.comp_hasDerivAt 0 hpath
      have h2 : HasDerivAt
          (fun t : ℝ ↦ ve (Function.update xe i (xe i + t • Pi.single μ 1)) i ν)
          (fderiv ℝ (fun w ↦ ve (Function.update xe i w) i ν) (xe i) (Pi.single μ 1)) 0 := by
        have hdiff_w : DifferentiableAt ℝ (fun w ↦ ve (Function.update xe i w) i ν) (xe i) := by
          have hup_d : DifferentiableAt ℝ (fun w ↦ Function.update xe i w) (xe i) :=
            differentiableAt_pi.mpr fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji, differentiableAt_const]
          exact (Function.update_eq_self i xe ▸ hve_diff).comp (xe i) hup_d
        have hpathw := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add (xe i)
        rw [one_smul] at hpathw
        have hwpt : xe i + (0 : ℝ) • Pi.single μ (1 : ℝ) = xe i := by simp
        have hdiff_w' : HasFDerivAt (fun w ↦ ve (Function.update xe i w) i ν)
            (fderiv ℝ (fun w ↦ ve (Function.update xe i w) i ν) (xe i))
            (xe i + (0 : ℝ) • Pi.single μ (1 : ℝ)) := by
          rw [hwpt]; exact hdiff_w.hasFDerivAt
        exact hdiff_w'.comp_hasDerivAt 0 hpathw
      exact h2.unique h1
    have hve_fderiv : fderiv ℝ (fun ye ↦ ve ye i ν) xe =
        ((fderiv ℝ (fun y ↦ v y i ν.1) x).comp (iotaZeroCLM a₀)) -
          ((fderiv ℝ (fun y ↦ v y i (a₀ i)) x).comp (iotaZeroCLM a₀)) :=
      ((hv_diff ν.1).sub (hv_diff (a₀ i))).fderiv
    have hD_fderiv (b a : A i) :
        D b a = fderiv ℝ (fun y ↦ v y i b) x (Pi.single i (Pi.single a (1 : ℝ))) := by
      let ea : A i → ℝ := Pi.single a (1 : ℝ)
      let eia : Weights ι A := Pi.single i ea
      have hpathw := ((hasDerivAt_id (0 : ℝ)).smul_const ea).const_add (x i)
      rw [one_smul] at hpathw
      have hup : (fun t : ℝ ↦ Function.update x i (x i + t • ea)) =
          fun t : ℝ ↦ x + t • eia := by
        ext t j c
        by_cases hji : j = i
        · subst hji; simp [ea, eia]
        · simp [eia, hji]
      have hd1 : HasDerivAt (fun t : ℝ ↦ v (Function.update x i (x i + t • ea)) i b)
          (D b a) (0 : ℝ) := by
        have hdw : DifferentiableAt ℝ (fun w ↦ v (Function.update x i w) i b) (x i) := by
          have hup_d : DifferentiableAt ℝ (fun w ↦ Function.update x i w) (x i) :=
            differentiableAt_pi.mpr fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji, differentiableAt_const]
          exact (Function.update_eq_self i x ▸ hv_comp b).comp (x i) hup_d
        have hwpt : x i + (0 : ℝ) • ea = x i := by simp
        have hdw' : HasFDerivAt (fun w ↦ v (Function.update x i w) i b)
            (fderiv ℝ (fun w ↦ v (Function.update x i w) i b) (x i))
            (x i + (0 : ℝ) • ea) := by
          rw [hwpt]; exact hdw.hasFDerivAt
        simpa only [Function.comp_def, id_eq] using hdw'.comp_hasDerivAt (0 : ℝ) hpathw
      have hd2 : HasDerivAt (fun t : ℝ ↦ v (Function.update x i (x i + t • ea)) i b)
          (fderiv ℝ (fun y ↦ v y i b) x eia) (0 : ℝ) := by
        simp_rw [congrFun hup]
        have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const eia).const_add x
        rw [one_smul] at hpath
        have hxpt : x + (0 : ℝ) • eia = x := by simp
        have hvc' : HasFDerivAt (fun y ↦ v y i b) (fderiv ℝ (fun y ↦ v y i b) x)
            (x + (0 : ℝ) • eia) := by
          rw [hxpt]; exact (hv_comp b).hasFDerivAt
        simpa only [Function.comp_def, id_eq] using hvc'.comp_hasDerivAt (0 : ℝ) hpath
      exact hd1.unique hd2
    dsimp only [B]
    rw [hB_fd, hve_fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, iotaZeroCLM_apply,
      iotaZeroLinear_apply_single]
    simp_rw [iotaZeroBasisVec_eq, Pi.single_sub, map_sub]
    rw [hD_fderiv ν.1 μ.1, hD_fderiv ν.1 (a₀ i), hD_fderiv (a₀ i) μ.1, hD_fderiv (a₀ i) (a₀ i)]
    ring
  have hxsum : ∑ a : A i, x i a = 1 := sum_iotaZero_eq_one a₀ xe i
  have hx0 : x i (a₀ i) = 1 - ∑ μ : EffAction A a₀ i, xe i μ := iotaZero_apply_base a₀ xe i
  have hxe_sum : ∑ μ : EffAction A a₀ i, xe i μ = 1 - x i (a₀ i) := by linarith
  simp_rw [hB_eq]
  have hrhs1 : (∑ a : A i, x i a * D a a) =
      x i (a₀ i) * D (a₀ i) (a₀ i) + ∑ μ : EffAction A a₀ i, xe i μ * D μ.1 μ.1 := by
    rw [sum_eq_base_add_sum_eff a₀ i (fun a ↦ x i a * D a a)]
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [x]
  have hrhs2 : (∑ a : A i, ∑ b : A i, x i a * x i b * D b a) =
      x i (a₀ i) * x i (a₀ i) * D (a₀ i) (a₀ i) +
      (∑ ν : EffAction A a₀ i, x i (a₀ i) * xe i ν * D ν.1 (a₀ i)) +
      (∑ μ : EffAction A a₀ i, xe i μ * x i (a₀ i) * D (a₀ i) μ.1) +
      ∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D ν.1 μ.1 := by
    rw [sum_eq_base_add_sum_eff a₀ i (fun a ↦ ∑ b : A i, x i a * x i b * D b a),
      sum_eq_base_add_sum_eff a₀ i (fun b ↦ x i (a₀ i) * x i b * D b (a₀ i))]
    have hinner : (∑ μ : EffAction A a₀ i, ∑ b : A i, x i μ.1 * x i b * D b μ.1) =
        (∑ μ : EffAction A a₀ i, xe i μ * x i (a₀ i) * D (a₀ i) μ.1) +
        ∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D ν.1 μ.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [sum_eq_base_add_sum_eff a₀ i (fun b ↦ x i μ.1 * x i b * D b μ.1)]
      congr 1
      · simp [x]
      · exact Finset.sum_congr rfl fun ν _ ↦ by simp [x]
    rw [hinner]
    have hνeq : (∑ ν : EffAction A a₀ i, x i (a₀ i) * x i ν.1 * D ν.1 (a₀ i)) =
        ∑ ν : EffAction A a₀ i, x i (a₀ i) * xe i ν * D ν.1 (a₀ i) :=
      Finset.sum_congr rfl fun ν _ ↦ by simp [x]
    rw [hνeq]
    ring
  rw [hrhs1, hrhs2]
  have hL1 : (∑ μ : EffAction A a₀ i, xe i μ * (D μ.1 μ.1 - D (a₀ i) μ.1 - D μ.1 (a₀ i) +
        D (a₀ i) (a₀ i))) =
      (∑ μ, xe i μ * D μ.1 μ.1) - (∑ μ, xe i μ * D (a₀ i) μ.1) -
        (∑ ν, xe i ν * D ν.1 (a₀ i)) + (1 - x i (a₀ i)) * D (a₀ i) (a₀ i) := by
    have hsplit : ∀ μ : EffAction A a₀ i,
        xe i μ * (D μ.1 μ.1 - D (a₀ i) μ.1 - D μ.1 (a₀ i) + D (a₀ i) (a₀ i)) =
          xe i μ * D μ.1 μ.1 - xe i μ * D (a₀ i) μ.1 - xe i μ * D μ.1 (a₀ i) +
            xe i μ * D (a₀ i) (a₀ i) := fun μ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hxe_sum]
  have hL2 : (∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i,
        xe i μ * xe i ν * (D ν.1 μ.1 - D (a₀ i) μ.1 - D ν.1 (a₀ i) + D (a₀ i) (a₀ i))) =
      (∑ μ, ∑ ν, xe i μ * xe i ν * D ν.1 μ.1) -
      (1 - x i (a₀ i)) * (∑ μ, xe i μ * D (a₀ i) μ.1) -
      (1 - x i (a₀ i)) * (∑ ν, xe i ν * D ν.1 (a₀ i)) +
      (1 - x i (a₀ i)) * (1 - x i (a₀ i)) * D (a₀ i) (a₀ i) := by
    have hsplit : ∀ μ ν : EffAction A a₀ i,
        xe i μ * xe i ν * (D ν.1 μ.1 - D (a₀ i) μ.1 - D ν.1 (a₀ i) + D (a₀ i) (a₀ i)) =
          xe i μ * xe i ν * D ν.1 μ.1 - xe i μ * xe i ν * D (a₀ i) μ.1 -
            xe i μ * xe i ν * D ν.1 (a₀ i) + xe i μ * xe i ν * D (a₀ i) (a₀ i) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha1 : (∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D (a₀ i) μ.1) =
        (1 - x i (a₀ i)) * ∑ μ : EffAction A a₀ i, xe i μ * D (a₀ i) μ.1 := by
      have hin : ∀ μ, (∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D (a₀ i) μ.1) =
          (xe i μ * D (a₀ i) μ.1) * (1 - x i (a₀ i)) := fun μ ↦ by
        rw [← hxe_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ by ring
      simp_rw [hin, ← Finset.sum_mul, mul_comm _ (1 - x i (a₀ i))]
    have ha2 : (∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D ν.1 (a₀ i)) =
        (1 - x i (a₀ i)) * ∑ ν : EffAction A a₀ i, xe i ν * D ν.1 (a₀ i) := by
      rw [Finset.sum_comm]
      have hin : ∀ ν, (∑ μ : EffAction A a₀ i, xe i μ * xe i ν * D ν.1 (a₀ i)) =
          (1 - x i (a₀ i)) * (xe i ν * D ν.1 (a₀ i)) := fun ν ↦ by
        rw [← hxe_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ by ring
      simp_rw [hin, ← Finset.mul_sum]
    have ha3 : (∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D (a₀ i) (a₀ i)) =
        (1 - x i (a₀ i)) * (1 - x i (a₀ i)) * D (a₀ i) (a₀ i) := by
      have hin : ∀ μ, (∑ ν : EffAction A a₀ i, xe i μ * xe i ν * D (a₀ i) (a₀ i)) =
          xe i μ * (1 - x i (a₀ i)) * D (a₀ i) (a₀ i) := fun μ ↦ by
        rw [← hxe_sum, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hin, ← Finset.sum_mul, hxe_sum]
    rw [ha1, ha2, ha3]
  have hm1 : (∑ ν : EffAction A a₀ i, x i (a₀ i) * xe i ν * D ν.1 (a₀ i)) =
      x i (a₀ i) * ∑ ν : EffAction A a₀ i, xe i ν * D ν.1 (a₀ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hm2 : (∑ μ : EffAction A a₀ i, xe i μ * x i (a₀ i) * D (a₀ i) μ.1) =
      x i (a₀ i) * ∑ μ : EffAction A a₀ i, xe i μ * D (a₀ i) μ.1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hL1, hL2, hm1, hm2]
  ring

/-- **Proposition `th:shah-divergence-repfield-result`** (`App-Incompressible.tex:22-131`):
the Shahshahani divergence of the effective replicator vector field equals
$\frac{1}{2} \sum_i \sum_{\alpha_i} (v_{i,\alpha_i}(x) - u_i(x))$. -/
theorem shahDiv_effRepField_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {xe : EffWeights A a₀} (hxe : xe ∈ openCornerOfCube a₀) :
    shahDiv a₀ (effRepField u a₀) xe =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ a : A i,
        (payoffField u (iotaZero a₀ xe) i a -
          GameTheory.multilinearPayoff u i (iotaZero a₀ xe)) := by
  rw [shahDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi := (mem_openCornerOfCube_iff a₀).mp hxe i
  have hGi_diff : ∀ μ ν, DifferentiableAt ℝ (fun w ↦ effShahMatrix (a₀ i) w μ ν) (xe i) := by
    intro μ ν
    simp only [effShahMatrix_apply]
    refine DifferentiableAt.add ?_ ?_
    · by_cases hμν : μ = ν
      · subst hμν
        simp only [ite_true]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ)
          μ).differentiableAt.inv (hxi.1 μ).ne'
      · simp only [hμν, ite_false]; exact differentiableAt_const 0
    · exact ((differentiableAt_const (1 : ℝ)).sub (DifferentiableAt.fun_sum fun ρ _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ)
          ρ).differentiableAt)).inv (sub_pos.mpr hxi.2).ne'
  have hGi_pos : 0 < (effShahMatrix (a₀ i) (xe i)).det :=
    (effShahMatrix_posDef (a₀ i) hxi).det_pos
  have hXi_diff : DifferentiableAt ℝ (fun w ↦ effRepField u a₀ (Function.update xe i w) i)
      (xe i) := by
    have hupd : DifferentiableAt ℝ (fun w : EffAction A a₀ i → ℝ ↦ Function.update xe i w)
        (xe i) :=
      differentiableAt_pi.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, differentiableAt_const]
    have hproj : DifferentiableAt ℝ (fun ye : EffWeights A a₀ ↦ ye i)
        (effRepField u a₀ (Function.update xe i (xe i))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) i).differentiableAt
    have hrep : DifferentiableAt ℝ (effRepField u a₀) (Function.update xe i (xe i)) :=
      (contDiff_effRepField u a₀).differentiable one_ne_zero (Function.update xe i (xe i))
    exact (hproj.comp (Function.update xe i (xe i)) hrep).comp (xe i) hupd
  have hshah_two : shahDivPlayer a₀ i (effRepField u a₀) xe =
      coordDiv (effShahMatrix (a₀ i)) (fun w ↦ effRepField u a₀ (Function.update xe i w) i)
        (xe i) := rfl
  rw [hshah_two, coordDiv_eq_two_terms hGi_diff hGi_pos hXi_diff]
  have h_indep : euclideanDiv (fun w ↦ effRepField u a₀ (Function.update xe i w) i) (xe i) =
      ∑ a : A i, (payoffField u (iotaZero a₀ xe) i a -
        GameTheory.multilinearPayoff u i (iotaZero a₀ xe)) :=
    fderiv_effRepField_diag_sum u a₀ xe i
  let x := iotaZero a₀ xe
  let ubar : ℝ := GameTheory.multilinearPayoff u i x
  have hx_sum : ∀ j, ∑ a : A j, x j a = 1 := sum_iotaZero_eq_one a₀ xe
  have hrep_mu (μ : EffAction A a₀ i) :
      effRepField u a₀ xe i μ = xe i μ * (payoffField u x i μ.1 - ubar) := by
    have hpi := congrFun (congrFun (piZero_repField_eq_effRepField u a₀ hx_sum) i) μ
    simp only [x, piZero_apply, repField_apply, piZero_iotaZero,
      ← multilinearPayoff_eq_sum_payoffField] at hpi
    simpa only [iotaZero_apply_eff, x, ubar] using hpi.symm
  have hrep_sum0 : (∑ μ : EffAction A a₀ i, xe i μ * (payoffField u x i μ.1 - ubar)) =
      -x i (a₀ i) * (payoffField u x i (a₀ i) - ubar) := by
    have hz : ∑ a : A i, repField u x i a = 0 := sum_repField_eq_zero u hx_sum i
    rw [sum_eq_base_add_sum_eff a₀ i (repField u x i)] at hz
    have heff : (∑ μ : EffAction A a₀ i, repField u x i μ.1) =
        ∑ μ : EffAction A a₀ i, xe i μ * (payoffField u x i μ.1 - ubar) :=
      Finset.sum_congr rfl fun μ _ ↦ by
        simp [repField_apply, ← multilinearPayoff_eq_sum_payoffField, x, ubar]
    rw [heff] at hz
    have hbase : repField u x i (a₀ i) = x i (a₀ i) * (payoffField u x i (a₀ i) - ubar) := by
      simp [repField_apply, ← multilinearPayoff_eq_sum_payoffField, ubar]
    rw [hbase] at hz
    linarith
  have h_dep :
      (∑ μ : EffAction A a₀ i,
        (fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i) (Pi.single μ 1) /
          Real.sqrt (effShahMatrix (a₀ i) (xe i)).det) *
          effRepField u a₀ (Function.update xe i (xe i)) i μ) =
        -(1 / 2 : ℝ) * ∑ a : A i, (payoffField u x i a - ubar) := by
    have hcongr :
        (∑ μ : EffAction A a₀ i,
          (fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i) (Pi.single μ 1) /
            Real.sqrt (effShahMatrix (a₀ i) (xe i)).det) *
            effRepField u a₀ (Function.update xe i (xe i)) i μ) =
          ∑ μ : EffAction A a₀ i,
            (-(1 / 2 : ℝ) * (payoffField u x i μ.1 - ubar) +
              (1 / 2 : ℝ) / x i (a₀ i) * (xe i μ * (payoffField u x i μ.1 - ubar))) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [fderiv_sqrt_det_effShahMatrix_div (a₀ i) hxi μ, Function.update_eq_self, hrep_mu μ]
      have hxμ : xe i μ ≠ 0 := (hxi.1 μ).ne'
      have hx0 : x i (a₀ i) = 1 - ∑ ρ : EffAction A a₀ i, xe i ρ := iotaZero_apply_base a₀ xe i
      rw [← hx0]
      field_simp [hxμ]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrep_sum0]
    have hx0_ne : x i (a₀ i) ≠ 0 := by
      rw [show x i (a₀ i) = 1 - ∑ ρ : EffAction A a₀ i, xe i ρ from iotaZero_apply_base a₀ xe i]
      exact (sub_pos.mpr hxi.2).ne'
    have hbase_simp : (1 / 2 : ℝ) / x i (a₀ i) * (-x i (a₀ i) * (payoffField u x i (a₀ i) - ubar)) =
        -(1 / 2 : ℝ) * (payoffField u x i (a₀ i) - ubar) := by
      field_simp [hx0_ne]
    rw [hbase_simp, sum_eq_base_add_sum_eff a₀ i (fun a ↦ payoffField u x i a - ubar)]
    ring
  rw [h_dep, h_indep]
  dsimp only [x, ubar]
  ring

/-- **Lemma `prop:equivalent-divergence-expressions`** (`App-Incompressible.tex:138-159`):
equivalent expression for $-\mathrm{div}\tilde{v}^\sharp(\tilde{x})$ in terms of player
barycenters. -/
theorem neg_shahDiv_effRepField_eq_barycenter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) {xe : EffWeights A a₀}
    (hxe : xe ∈ openCornerOfCube a₀) :
    -shahDiv a₀ (effRepField u a₀) xe =
      (1 / 2 : ℝ) * ∑ i : ι, (Fintype.card (A i) : ℝ) *
        ∑ a : A i, payoffField u (iotaZero a₀ xe) i a *
          (iotaZero a₀ xe i a - (barycenterProfile (ι := ι) (A := A) i).weights a) := by
  rw [shahDiv_effRepField_eq u a₀ hxe, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ a : A i, (payoffField u (iotaZero a₀ xe) i a -
        GameTheory.multilinearPayoff u i (iotaZero a₀ xe)) =
      (∑ a : A i, payoffField u (iotaZero a₀ xe) i a) -
        (Fintype.card (A i) : ℝ) * GameTheory.multilinearPayoff u i (iotaZero a₀ xe) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmult : GameTheory.multilinearPayoff u i (iotaZero a₀ xe) =
      ∑ a : A i, payoffField u (iotaZero a₀ xe) i a * iotaZero a₀ xe i a := by
    rw [multilinearPayoff_eq_sum_payoffField]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hrhs : (∑ a : A i, payoffField u (iotaZero a₀ xe) i a *
        (iotaZero a₀ xe i a - (barycenterProfile (ι := ι) (A := A) i).weights a)) =
      GameTheory.multilinearPayoff u i (iotaZero a₀ xe) -
        (Fintype.card (A i) : ℝ)⁻¹ * ∑ a : A i, payoffField u (iotaZero a₀ xe) i a := by
    simp_rw [barycenterProfile_weights_apply, mul_sub, Finset.sum_sub_distrib, ← hmult,
      ← Finset.sum_mul, mul_comm _ (Fintype.card (A i) : ℝ)⁻¹]
  rw [hsum, hrhs]
  field_simp [hcard]
  ring

end ShahshahaniDivergenceFormula

section EuclideanProjectionContrast

/-- Euclidean projection dynamics vector field on the ambient simplex
(`App-Incompressible.tex:354`):
$\dot x_{i,\alpha} = v_{i,\alpha}(x) - |\mathcal{A}_i|^{-1} \sum_\beta v_{i,\beta}(x)$. -/
noncomputable def projField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) : Weights ι A :=
  fun i a ↦ payoffField u x i a - (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, payoffField u x i b

/-- Effective representation `piZero a₀ ∘ projField u ∘ iotaZero a₀` of the Euclidean projection
dynamics on `EffWeights A a₀`. -/
noncomputable def effProjField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) : EffWeights A a₀ :=
  piZero a₀ (projField u (iotaZero a₀ xe))

/-- Euclidean projection dynamics are divergence-free relative to the Euclidean metric for **every**
finite game (`App-Incompressible.tex:349-363`), contrasting with `thm:harmonic`. -/
theorem euclideanDiv_effProjField_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) (xe : EffWeights A a₀) (i : ι) :
    euclideanDiv (fun w ↦ effProjField u a₀ (Function.update xe i w) i) (xe i) = 0 := by
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hconst : (fun w : EffAction A a₀ i → ℝ ↦
        effProjField u a₀ (Function.update xe i w) i μ) =
      fun _ ↦ effProjField u a₀ xe i μ := by
    ext w
    have hupd : iotaZero a₀ (Function.update xe i w) =
        Function.update (iotaZero a₀ xe) i (iotaZero a₀ (Function.update xe i w) i) := by
      ext j b
      by_cases hji : j = i
      · subst hji; simp
      · by_cases hb : b = a₀ j
        · subst hb; simp [Function.update_of_ne hji]
        · simp [Function.update_of_ne hji, hb]
    simp only [effProjField, piZero_apply, projField]
    rw [hupd]
    simp only [payoffField_update_self]
  simp [hconst]

end EuclideanProjectionContrast

end Papers.arxiv_2405_07224
