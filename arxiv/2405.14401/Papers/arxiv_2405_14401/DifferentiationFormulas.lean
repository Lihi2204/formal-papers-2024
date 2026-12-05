module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingbo Xia, Congquan Yan, Danjun Zhao, and Jingming Zhu, "Roots and logarithms of multipliers",
arXiv:2405.14401 (staged LaTeX source; published in Proc. Amer. Math. Soc., 2025,
DOI: https://doi.org/10.1090/proc/17094), https://arxiv.org/abs/2405.14401.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.UnitBallSpace.RadialDerivative
public import Papers.arxiv_2405_14401.ExplicitCoefficients

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Higher Radial-Derivative Formulas for Powers and Logarithms

Formalization of the multi-index Faà di Bruno formula, its radial-derivative counterpart on open
domains in $\mathbb{C}^n$, the linear-algebraic inversion identity expressing $X_{f,r} h$ in terms
of integer-power Leibniz sums, and the higher radial-derivative formulas for real powers,
reciprocals, and holomorphic logarithms on the open Euclidean unit ball.

## Main declarations

- `faaDiBrunoIndices`, `faaDiBrunoIndices_def`, `mem_faaDiBrunoIndices_iff`,
  `faaDiBrunoIndicesOfLen`, `faaDiBrunoIndicesOfLen_def`,
  `mem_faaDiBrunoIndicesOfLen_iff`, `sum_le_of_mem_faaDiBrunoIndices`,
  `one_le_sum_of_mem_faaDiBrunoIndices`, `biUnion_faaDiBrunoIndicesOfLen`:
  weighted multi-index sets $A_\nu$ and $A_{\nu, i}$ and their partition properties.
- `faaDiBrunoCoeff`, `faaDiBrunoCoeff_def`, `iteratedDeriv_comp_faaDiBruno`,
  `iterate_radialDeriv_comp_faaDiBruno`:
  combinatorial Faà di Bruno coefficients and multi-index Faà di Bruno formulas.
- `iterate_radialDeriv_pow`, `iterate_radialDeriv_exp_mul_log`,
  `iterate_radialDeriv_unitBallRpow`, `iterate_radialDeriv_log`,
  `iterate_radialDeriv_unitBallLog`:
  Faà di Bruno expansions of $R^\nu(f^k)$, $R^\nu(e^{t g})$, $R^\nu(f^t)$, $R^\nu g$, and
  $R^\nu(\log f)$.
- `radialDiffAux`, `radialDiffAux_def`, `sum_invEntry_mul_leibniz_eq_radialDiffAux`:
  auxiliary higher radial-derivative expression $X_{f,i} h$ and its matrix-inversion identity.
- `iterate_radialDeriv_exp_mul_log_mul_sub`, `iterate_radialDeriv_unitBallRpow_mul_sub`,
  `exists_radialDeriv_rpow_formula`, `iterate_radialDeriv_unitBallRpow_mul_eq_sum`,
  `iterate_radialDeriv_inv_mul`:
  explicit, branch-independent, existential, and rearranged higher radial-derivative formulas for
  real powers $f^t$, and the Cao–He–Zhu reciprocal formula at $t = -1$.
- `iterate_radialDeriv_log_mul_sub`, `iterate_radialDeriv_unitBallLog_mul_sub`,
  `exists_radialDeriv_log_formula`, `iterate_radialDeriv_log_mul_eq_sum`:
  explicit, branch-independent, existential, and rearranged higher radial-derivative formulas for
  holomorphic logarithms on `Complex.unitBall n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.14401`):
- Section 3, eq. (3.1): `faaDiBrunoIndices`, `faaDiBrunoIndicesOfLen`, `faaDiBrunoCoeff`,
  `iteratedDeriv_comp_faaDiBruno`, `iterate_radialDeriv_comp_faaDiBruno`.
- Section 3, Lemma 3.1 / eq. (3.4): `iterate_radialDeriv_pow`, `radialDiffAux`,
  `sum_invEntry_mul_leibniz_eq_radialDiffAux`.
- Section 1 & 3, Proposition 1.5 / eqs. (1.3), (3.6)–(3.7) & Section 2 rearranged identity:
  `iterate_radialDeriv_exp_mul_log`, `iterate_radialDeriv_unitBallRpow`,
  `iterate_radialDeriv_exp_mul_log_mul_sub`, `iterate_radialDeriv_unitBallRpow_mul_sub`,
  `exists_radialDeriv_rpow_formula`, `iterate_radialDeriv_unitBallRpow_mul_eq_sum`.
- Section 1, Cao–He–Zhu formula eq. (1.2): `iterate_radialDeriv_inv_mul`.
- Section 1 & 3, Proposition 1.6 / eqs. (1.4), (3.9)–(3.10) & Section 2 rearranged identity:
  `iterate_radialDeriv_log`, `iterate_radialDeriv_unitBallLog`,
  `iterate_radialDeriv_log_mul_sub`, `iterate_radialDeriv_unitBallLog_mul_sub`,
  `exists_radialDeriv_log_formula`, `iterate_radialDeriv_log_mul_eq_sum`.

## Formalization Notes

None.
-/

public section

open Complex Filter Set Topology

namespace Papers.arxiv_2405_14401

/-! ### Multi-index sets and Faà di Bruno's formula -/

section FaaDiBruno

/-- The finite set of multi-indices $\alpha : \mathrm{Fin}\ \nu \to \mathbb{N}$ satisfying
$\sum_{j=0}^{\nu-1} (j + 1) \alpha_j = \nu$. -/
def faaDiBrunoIndices (ν : ℕ) : Finset (Fin ν → ℕ) :=
  (Fintype.piFinset fun _ : Fin ν ↦ Finset.range (ν + 1)).filter
    fun α ↦ ∑ j : Fin ν, (j.1 + 1) * α j = ν

theorem faaDiBrunoIndices_def (ν : ℕ) :
    faaDiBrunoIndices ν =
      (Fintype.piFinset fun _ : Fin ν ↦ Finset.range (ν + 1)).filter
        fun α ↦ ∑ j : Fin ν, (j.1 + 1) * α j = ν := by rw [faaDiBrunoIndices]

@[simp, grind =]
theorem mem_faaDiBrunoIndices_iff {ν : ℕ} {α : Fin ν → ℕ} :
    α ∈ faaDiBrunoIndices ν ↔ ∑ j : Fin ν, (j.1 + 1) * α j = ν := by
  rw [faaDiBrunoIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hle₁ : α j ≤ (j.1 + 1) * α j := Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.1)
  have hle₂ : (j.1 + 1) * α j ≤ ∑ i : Fin ν, (i.1 + 1) * α i :=
    Finset.single_le_sum (f := fun i : Fin ν ↦ (i.1 + 1) * α i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- The finite set of multi-indices $\alpha \in A_\nu$ of total degree
$\sum_{j=0}^{\nu-1} \alpha_j = i$. -/
def faaDiBrunoIndicesOfLen (ν i : ℕ) : Finset (Fin ν → ℕ) :=
  (faaDiBrunoIndices ν).filter fun α ↦ ∑ j : Fin ν, α j = i

theorem faaDiBrunoIndicesOfLen_def (ν i : ℕ) :
    faaDiBrunoIndicesOfLen ν i = (faaDiBrunoIndices ν).filter fun α ↦ ∑ j : Fin ν, α j = i := by
  rw [faaDiBrunoIndicesOfLen]

@[simp, grind =]
theorem mem_faaDiBrunoIndicesOfLen_iff {ν i : ℕ} {α : Fin ν → ℕ} :
    α ∈ faaDiBrunoIndicesOfLen ν i ↔
      ∑ j : Fin ν, (j.1 + 1) * α j = ν ∧ ∑ j : Fin ν, α j = i := by
  rw [faaDiBrunoIndicesOfLen_def, Finset.mem_filter, mem_faaDiBrunoIndices_iff]

/-- Every multi-index $\alpha \in A_\nu$ has total degree at most $\nu$. -/
theorem sum_le_of_mem_faaDiBrunoIndices {ν : ℕ} {α : Fin ν → ℕ}
    (hα : α ∈ faaDiBrunoIndices ν) : ∑ j : Fin ν, α j ≤ ν :=
  (Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.1)).trans_eq
    (mem_faaDiBrunoIndices_iff.mp hα)

/-- For $1 \le \nu$, every multi-index $\alpha \in A_\nu$ has total degree at least $1$. -/
theorem one_le_sum_of_mem_faaDiBrunoIndices {ν : ℕ} (hν : 1 ≤ ν) {α : Fin ν → ℕ}
    (hα : α ∈ faaDiBrunoIndices ν) : 1 ≤ ∑ j : Fin ν, α j := by
  by_contra hlt
  have hall : ∀ j : Fin ν, α j = 0 := fun j ↦
    Finset.sum_eq_zero_iff.mp (by omega) j (Finset.mem_univ j)
  have hw := mem_faaDiBrunoIndices_iff.mp hα
  simp only [hall, mul_zero, Finset.sum_const_zero] at hw
  omega

/-- For $1 \le \nu$, the sets `faaDiBrunoIndicesOfLen ν i` for $1 \le i \le \nu$ partition
`faaDiBrunoIndices ν`. -/
theorem biUnion_faaDiBrunoIndicesOfLen {ν : ℕ} (hν : 1 ≤ ν) :
    (Finset.Icc 1 ν).biUnion (faaDiBrunoIndicesOfLen ν) = faaDiBrunoIndices ν := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_faaDiBrunoIndicesOfLen_iff,
    mem_faaDiBrunoIndices_iff]
  refine ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨∑ j : Fin ν, α j, ?_, h, rfl⟩⟩
  have hmem : α ∈ faaDiBrunoIndices ν := mem_faaDiBrunoIndices_iff.mpr h
  exact ⟨one_le_sum_of_mem_faaDiBrunoIndices hν hmem, sum_le_of_mem_faaDiBrunoIndices hmem⟩

private lemma pairwiseDisjoint_faaDiBrunoIndicesOfLen (ν : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 ν : Set ℕ) (faaDiBrunoIndicesOfLen ν) := by
  intro i _ j _ hij
  change Disjoint (faaDiBrunoIndicesOfLen ν i) (faaDiBrunoIndicesOfLen ν j)
  rw [Finset.disjoint_left]
  intro α hi hj
  exact hij ((mem_faaDiBrunoIndicesOfLen_iff.mp hi).2.symm.trans
    (mem_faaDiBrunoIndicesOfLen_iff.mp hj).2)

/-- The combinatorial multiplicity $b_\alpha$ in the one-dimensional Faà di Bruno formula, counting
ordered finpartitions of `Fin ν` whose part-size multiplicities match `α`. -/
noncomputable def faaDiBrunoCoeff {ν : ℕ} (α : Fin ν → ℕ) : ℕ :=
  (Finset.univ.filter fun c : OrderedFinpartition ν ↦
    ∀ j : Fin ν,
      (Finset.univ.filter fun k : Fin c.length ↦ c.partSize k = j.1 + 1).card = α j).card

theorem faaDiBrunoCoeff_def {ν : ℕ} (α : Fin ν → ℕ) :
    faaDiBrunoCoeff α =
      (Finset.univ.filter fun c : OrderedFinpartition ν ↦
        ∀ j : Fin ν,
          (Finset.univ.filter fun k : Fin c.length ↦ c.partSize k = j.1 + 1).card = α j).card := by
  rw [faaDiBrunoCoeff]

private def partSizeIdx {ν : ℕ} (c : OrderedFinpartition ν) (k : Fin c.length) : Fin ν :=
  ⟨c.partSize k - 1, by have := c.partSize_pos k; have := c.partSize_le k; omega⟩

private lemma partSizeIdx_eq_iff {ν : ℕ} (c : OrderedFinpartition ν) (k : Fin c.length)
    (j : Fin ν) : partSizeIdx c k = j ↔ c.partSize k = j.1 + 1 := by
  have := c.partSize_pos k
  simp only [Fin.ext_iff, partSizeIdx]
  omega

private def partProfile {ν : ℕ} (c : OrderedFinpartition ν) : Fin ν → ℕ :=
  fun j ↦ (Finset.univ.filter fun k : Fin c.length ↦ c.partSize k = j.1 + 1).card

private lemma sum_partProfile {ν : ℕ} (c : OrderedFinpartition ν) :
    ∑ j : Fin ν, partProfile c j = c.length := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := partSizeIdx c)
    (s := (Finset.univ : Finset (Fin c.length))) (t := (Finset.univ : Finset (Fin ν)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  rw [hfib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [partProfile, partSizeIdx_eq_iff]

private lemma partProfile_mem_faaDiBrunoIndices {ν : ℕ} (c : OrderedFinpartition ν) :
    partProfile c ∈ faaDiBrunoIndices ν := by
  rw [mem_faaDiBrunoIndices_iff]
  have hcard : ∑ k : Fin c.length, c.partSize k = ν := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  calc ∑ j : Fin ν, (j.1 + 1) * partProfile c j
      = ∑ j : Fin ν,
          ∑ k ∈ Finset.univ.filter (fun k : Fin c.length ↦ partSizeIdx c k = j), c.partSize k :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hcongr :
              ∑ k ∈ Finset.univ.filter (fun k : Fin c.length ↦ partSizeIdx c k = j), c.partSize k =
                ∑ _k ∈ Finset.univ.filter (fun k : Fin c.length ↦ c.partSize k = j.1 + 1),
                  (j.1 + 1) :=
            Finset.sum_congr (by ext k; simp [partSizeIdx_eq_iff]) fun k hk ↦
              (Finset.mem_filter.mp hk).2
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, partProfile]
    _ = ∑ k : Fin c.length, c.partSize k :=
        Finset.sum_fiberwise_of_maps_to (g := partSizeIdx c)
          (t := (Finset.univ : Finset (Fin ν))) (fun _ _ ↦ Finset.mem_univ _) _
    _ = ν := hcard

private lemma prod_partSize_eq_prod_pow {ν : ℕ} (c : OrderedFinpartition ν) (u : ℕ → ℂ) :
    ∏ k : Fin c.length, u (c.partSize k) = ∏ j : Fin ν, u (j.1 + 1) ^ (partProfile c j) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := partSizeIdx c)
    (t := (Finset.univ : Finset (Fin ν))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcongr : ∏ k ∈ Finset.univ.filter (fun k : Fin c.length ↦ partSizeIdx c k = j),
      u (c.partSize k) =
      ∏ _k ∈ Finset.univ.filter (fun k : Fin c.length ↦ c.partSize k = j.1 + 1), u (j.1 + 1) :=
    Finset.prod_congr (by ext k; simp [partSizeIdx_eq_iff]) fun k hk ↦ by
      rw [(Finset.mem_filter.mp hk).2]
  rw [hcongr, Finset.prod_const, partProfile]

/-- **Multi-index Faà di Bruno formula for one-dimensional complex functions.** For `ν : ℕ` and
functions `F, G : ℂ → ℂ` that are `C^ν` at `G x` and `x` respectively,
`(F ∘ G)^(ν)(x) = ∑_{α ∈ A_ν} b_α F^(|α|)(G x) ∏_j (G^(j+1)(x))^(α_j)`. -/
theorem iteratedDeriv_comp_faaDiBruno {ν : ℕ} {F G : ℂ → ℂ} {x : ℂ}
    (hF : ContDiffAt ℂ ν F (G x)) (hG : ContDiffAt ℂ ν G x) :
    iteratedDeriv ν (F ∘ G) x =
      ∑ α ∈ faaDiBrunoIndices ν,
        (faaDiBrunoCoeff α : ℂ) * iteratedDeriv (∑ j, α j) F (G x) *
          ∏ j : Fin ν, (iteratedDeriv (j.1 + 1) G x) ^ (α j) := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hF hG le_rfl,
    ← Finset.sum_fiberwise_of_maps_to (g := partProfile) (t := faaDiBrunoIndices ν)
      (fun c _ ↦ partProfile_mem_faaDiBrunoIndices c)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hconst : ∀ c ∈ Finset.univ.filter (fun c : OrderedFinpartition ν ↦ partProfile c = α),
      iteratedDeriv c.length F (G x) * ∏ k : Fin c.length, iteratedDeriv (c.partSize k) G x =
        iteratedDeriv (∑ j, α j) F (G x) *
          ∏ j : Fin ν, (iteratedDeriv (j.1 + 1) G x) ^ (α j) := fun c hc ↦ by
    have hprof : partProfile c = α := (Finset.mem_filter.mp hc).2
    rw [prod_partSize_eq_prod_pow c (fun r ↦ iteratedDeriv r G x), ← sum_partProfile c, hprof]
  have hcard :
      (Finset.univ.filter fun c : OrderedFinpartition ν ↦ partProfile c = α).card =
        faaDiBrunoCoeff α := by
    rw [faaDiBrunoCoeff_def]
    exact congrArg Finset.card (by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, partProfile, funext_iff])
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

/-- **Multi-index Faà di Bruno formula for iterated radial derivatives.** For an open set
`U ⊆ EuclideanSpace ℂ (Fin n)`, `f` holomorphic on `U`, `z ∈ U`, `F : ℂ → ℂ` analytic at `f z`,
and `ν : ℕ`,
`(R^ν (F ∘ f))(z) = ∑_{α ∈ A_ν} b_α F^(|α|)(f z) ∏_j ((R^(j+1) f)(z))^(α_j)`. -/
theorem iterate_radialDeriv_comp_faaDiBruno {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F (f z))
    (ν : ℕ) :
    (radialDeriv^[ν] (F ∘ f)) z =
      ∑ α ∈ faaDiBrunoIndices ν,
        (faaDiBrunoCoeff α : ℂ) * iteratedDeriv (∑ j, α j) F (f z) *
          ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := by
  obtain ⟨W, hW_sub, hW_open, hfzW⟩ := mem_nhds_iff.mp hF.eventually_analyticAt
  have hFW : DifferentiableOn ℂ F W :=
    fun _ hw ↦ (hW_sub hw).differentiableAt.differentiableWithinAt
  have hV_open : IsOpen (U ∩ f ⁻¹' W) := hf.continuousOn.isOpen_inter_preimage hU hW_open
  have hFf_diff : DifferentiableOn ℂ (F ∘ f) (U ∩ f ⁻¹' W) :=
    hFW.comp (hf.mono Set.inter_subset_left) (fun _ hx ↦ hx.2)
  have hslice_cd : ContDiffAt ℂ ν (fun u : ℂ ↦ f (Complex.exp u • z)) 0 :=
    ((DifferentiableOn.analyticAt (s := {u : ℂ | Complex.exp u • z ∈ U})
      (fun _ hu ↦ (hasDerivAt_comp_exp_smul hU hf hu).differentiableAt.differentiableWithinAt)
      ((hU.preimage (Complex.continuous_exp.smul continuous_const)).mem_nhds
        (by simpa using hz))).contDiffAt).of_le le_top
  rw [← iteratedDeriv_comp_exp_smul_zero hV_open hFf_diff ⟨hz, hfzW⟩ ν]
  change iteratedDeriv ν (F ∘ fun u : ℂ ↦ f (Complex.exp u • z)) 0 = _
  rw [iteratedDeriv_comp_faaDiBruno (by simpa using hF.contDiffAt.of_le le_top) hslice_cd]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Complex.exp_zero, one_smul]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
    rw [iteratedDeriv_comp_exp_smul_zero hU hf hz (j.1 + 1)])

end FaaDiBruno

/-! ### Explicit radial-derivative expansions for powers, real powers, and logarithms -/

section RadialExpansions

private lemma iteratedDeriv_pow_eq_betaEntry (r k : ℕ) (w : ℂ) :
    iteratedDeriv r (fun z : ℂ ↦ z ^ k) w = (betaEntry r k : ℂ) * w ^ (k - r) := by
  induction r generalizing k with
  | zero =>
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [div_self hkf]
  | succ r ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      have hderiv : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := funext fun _ ↦ deriv_const _ _
      simp [hderiv]
    | succ k =>
      have hderiv : deriv (fun z : ℂ ↦ z ^ (k + 1)) =
          fun z : ℂ ↦ ((k + 1 : ℕ) : ℂ) * z ^ k := funext fun z ↦ by
        rw [(hasDerivAt_pow (k + 1) z).deriv]; simp [Nat.cast_add, Nat.cast_one]
      rw [hderiv, iteratedDeriv_const_mul_field, ih k, Nat.succ_sub_succ, ← mul_assoc]
      congr 1
      by_cases hle : r ≤ k
      · rw [betaEntry_of_le hle, betaEntry_of_le (Nat.succ_le_succ hle), Nat.succ_sub_succ,
          Nat.factorial_succ]
        push_cast; ring
      · have hgt : k < r := Nat.lt_of_not_ge hle
        rw [betaEntry_of_gt hgt, betaEntry_of_gt (Nat.succ_lt_succ hgt)]; simp

private noncomputable def localLogBranch (a v : ℂ) : ℂ := a + Complex.log (v / Complex.exp a)

private lemma hasDerivAt_localLogBranch {a v : ℂ} (hv : v / Complex.exp a ∈ Complex.slitPlane) :
    HasDerivAt (localLogBranch a) v⁻¹ v := by
  have hv0 : v ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hv (by simp [h])
  have h1 : HasDerivAt (fun w : ℂ ↦ w / Complex.exp a) (Complex.exp a)⁻¹ v := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' v).div_const (Complex.exp a)
  have h2 := (Complex.hasDerivAt_log hv).comp v h1
  have hsimp : (v / Complex.exp a)⁻¹ * (Complex.exp a)⁻¹ = v⁻¹ := by
    field_simp [hv0, Complex.exp_ne_zero a]
  rw [hsimp] at h2
  exact h2.const_add a

private lemma analyticAt_localLogBranch {a v : ℂ} (hv : v / Complex.exp a ∈ Complex.slitPlane) :
    AnalyticAt ℂ (localLogBranch a) v :=
  DifferentiableOn.analyticAt (s := {w : ℂ | w / Complex.exp a ∈ Complex.slitPlane})
    (fun _ hw ↦ (hasDerivAt_localLogBranch hw).differentiableAt.differentiableWithinAt)
    ((Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)).mem_nhds hv)

private lemma localLogBranch_exp {a w : ℂ} (h₁ : -Real.pi < (w - a).im)
    (h₂ : (w - a).im ≤ Real.pi) : localLogBranch a (Complex.exp w) = w := by
  rw [localLogBranch, ← Complex.exp_sub, Complex.log_exp h₁ h₂]; ring

private lemma hasDerivAt_inv_pow {w : ℂ} (hw : w ≠ 0) (r : ℕ) :
    HasDerivAt (fun v : ℂ ↦ v⁻¹ ^ r) (-(r : ℂ) * w⁻¹ ^ (r + 1)) w := by
  cases r with
  | zero => simpa using hasDerivAt_const w (1 : ℂ)
  | succ r =>
    convert (hasDerivAt_inv hw).fun_pow (r + 1) using 1
    rw [Nat.add_sub_cancel, inv_pow]; ring

private lemma iteratedDeriv_inv (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    iteratedDeriv n (fun v : ℂ ↦ v⁻¹) w = (vCoeff (n + 1) : ℂ) * w⁻¹ ^ (n + 1) := by
  induction n generalizing w with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun v : ℂ ↦ v⁻¹) =ᶠ[nhds w]
        fun v : ℂ ↦ (vCoeff (n + 1) : ℂ) * v⁻¹ ^ (n + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv; exact ih hv
    rw [hev.deriv_eq, ((hasDerivAt_inv_pow hw (n + 1)).const_mul (vCoeff (n + 1) : ℂ)).deriv,
      vCoeff_succ, vCoeff_succ, Nat.factorial_succ]
    push_cast; rw [pow_succ]; ring

private lemma iteratedDeriv_localLogBranch {a w : ℂ} (hw : w / Complex.exp a ∈ Complex.slitPlane)
    {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv r (localLogBranch a) w = (vCoeff r : ℂ) * w⁻¹ ^ r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hopen : IsOpen {v : ℂ | v / Complex.exp a ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)
  have hw0 : w ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hw (by simp [h])
  have hev : deriv (localLogBranch a) =ᶠ[nhds w] fun v : ℂ ↦ v⁻¹ := by
    filter_upwards [hopen.mem_nhds hw] with v hv; exact (hasDerivAt_localLogBranch hv).deriv
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_inv n hw0]

private lemma iteratedDeriv_exp_mul_localLogBranch (a : ℂ) (t : ℝ) (r : ℕ) {w : ℂ}
    (hw : w / Complex.exp a ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦ Complex.exp ((t : ℂ) * localLogBranch a v)) w =
      (uCoeff t r : ℂ) * Complex.exp ((t : ℂ) * localLogBranch a w) * w⁻¹ ^ r := by
  induction r generalizing w with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {v : ℂ | v / Complex.exp a ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)
    have hw0 : w ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hw (by simp [h])
    have hev : iteratedDeriv r (fun v : ℂ ↦ Complex.exp ((t : ℂ) * localLogBranch a v)) =ᶠ[nhds w]
        fun v : ℂ ↦ (uCoeff t r : ℂ) *
          (Complex.exp ((t : ℂ) * localLogBranch a v) * v⁻¹ ^ r) := by
      filter_upwards [hopen.mem_nhds hw] with v hv; rw [ih hv, mul_assoc]
    have hE := ((hasDerivAt_localLogBranch hw).const_mul (t : ℂ)).cexp
    have hprod := (hE.fun_mul (hasDerivAt_inv_pow hw0 r)).const_mul (uCoeff t r : ℂ)
    rw [hev.deriv_eq, hprod.deriv, uCoeff_succ]
    push_cast; rw [pow_succ]; ring

private lemma exists_open_eqOn_localLogBranch {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ∃ V : Set (EuclideanSpace ℂ (Fin n)),
      IsOpen V ∧ z ∈ V ∧ Set.EqOn g (localLogBranch (g z) ∘ f) V := by
  let V : Set (EuclideanSpace ℂ (Fin n)) :=
    unitBall n ∩ (fun x ↦ |(g x - g z).im|) ⁻¹' Set.Iio Real.pi
  have hcont : ContinuousOn (fun x ↦ |(g x - g z).im|) (unitBall n) :=
    (continuous_abs.comp Complex.continuous_im).comp_continuousOn
      (hg.continuousOn.sub continuousOn_const)
  refine ⟨V, hcont.isOpen_inter_preimage (isOpen_unitBall n) isOpen_Iio,
    ⟨hz, by simp [Real.pi_pos]⟩, fun x hx ↦ ?_⟩
  have hlt : |(g x - g z).im| < Real.pi := hx.2
  simp only [Function.comp_apply, ← hexp x hx.1]
  exact (localLogBranch_exp (by linarith [(abs_lt.mp hlt).1]) (abs_lt.mp hlt).2.le).symm

/-- **Faà di Bruno expansion of $R^\nu(f^k)$.** For an open set `U ⊆ EuclideanSpace ℂ (Fin n)`,
`f` holomorphic on `U`, `z ∈ U`, `k : ℕ`, and `1 ≤ ν`,
`(R^ν (f^k))(z) = ∑_{i=1}^ν β_{i,k} f(z)^(k-i) ∑_{α ∈ A_{ν,i}} b_α ∏_j ((R^(j+1) f)(z))^(α_j)`.
-/
theorem iterate_radialDeriv_pow {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) (k : ℕ) {ν : ℕ} (hν : 1 ≤ ν) :
    (radialDeriv^[ν] (fun x ↦ f x ^ k)) z =
      ∑ i ∈ Finset.Icc 1 ν,
        (betaEntry i k : ℂ) * (f z) ^ (k - i) *
          ∑ α ∈ faaDiBrunoIndicesOfLen ν i,
            (faaDiBrunoCoeff α : ℂ) * ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := by
  have hpow_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ k) (f z) :=
    (differentiable_id.fun_pow k).analyticAt (f z)
  change (radialDeriv^[ν] ((fun w : ℂ ↦ w ^ k) ∘ f)) z = _
  rw [iterate_radialDeriv_comp_faaDiBruno hU hf hz hpow_an ν,
    ← biUnion_faaDiBrunoIndicesOfLen hν,
    Finset.sum_biUnion (pairwiseDisjoint_faaDiBrunoIndicesOfLen ν)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [(mem_faaDiBrunoIndicesOfLen_iff.mp hα).2, iteratedDeriv_pow_eq_betaEntry i k (f z)]
  ring

/-- **Faà di Bruno expansion of $R^\nu(e^{t g})$ for any holomorphic logarithm `g` of `f`.** For
holomorphic `f, g` on `unitBall n` satisfying `exp (g w) = f w` on `unitBall n`, `z ∈ unitBall n`,
`t : ℝ`, and `ν : ℕ`,
`(R^ν (e^{t g}))(z) = ∑_{α ∈ A_ν} b_α u_t(|α|) e^{t g(z)} f(z)^{-|α|} ∏_j ((R^(j+1) f)(z))^(α_j)`.
-/
theorem iterate_radialDeriv_exp_mul_log {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) (t : ℝ) (ν : ℕ) :
    (radialDeriv^[ν] (fun x ↦ Complex.exp ((t : ℂ) * g x))) z =
      ∑ α ∈ faaDiBrunoIndices ν,
        (faaDiBrunoCoeff α : ℂ) * (uCoeff t (∑ j, α j) : ℂ) *
          Complex.exp ((t : ℂ) * g z) * (f z)⁻¹ ^ (∑ j, α j) *
            ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := by
  obtain ⟨V, hV_open, hzV, hEq⟩ := exists_open_eqOn_localLogBranch hg hexp hz
  let F : ℂ → ℂ := fun w ↦ Complex.exp ((t : ℂ) * localLogBranch (g z) w)
  have hEqF : Set.EqOn (fun x ↦ Complex.exp ((t : ℂ) * g x)) (F ∘ f) V :=
    fun _ hx ↦ by simp only [F, Function.comp_apply, hEq hx]
  have hslit : f z / Complex.exp (g z) ∈ Complex.slitPlane := by
    rw [← hexp z hz, div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane
  have hF_an : AnalyticAt ℂ F (f z) :=
    DifferentiableOn.analyticAt (s := {w : ℂ | w / Complex.exp (g z) ∈ Complex.slitPlane})
      (fun _ hw ↦ (((hasDerivAt_localLogBranch hw).const_mul (t : ℂ)).cexp).differentiableAt
        |>.differentiableWithinAt)
      ((Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)).mem_nhds hslit)
  rw [iterate_radialDeriv_congr hV_open hEqF ν hzV,
    iterate_radialDeriv_comp_faaDiBruno (isOpen_unitBall n) hf hz hF_an ν]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hloc : localLogBranch (g z) (f z) = g z := by
    simpa only [Function.comp_apply] using (hEq hzV).symm
  rw [iteratedDeriv_exp_mul_localLogBranch (g z) t (∑ j, α j) hslit, hloc]
  ring

/-- **Faà di Bruno expansion of $R^\nu(f^t)$ for the canonical power `unitBallRpow`.** For
holomorphic nowhere-vanishing `f` on `unitBall n`, `z ∈ unitBall n`, `t : ℝ`, and `ν : ℕ`,
`(R^ν (f^t))(z) = ∑_{α ∈ A_ν} b_α u_t(|α|) f^t(z) f(z)^{-|α|} ∏_j ((R^(j+1) f)(z))^(α_j)`. -/
theorem iterate_radialDeriv_unitBallRpow {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) (t : ℝ) (ν : ℕ) :
    (radialDeriv^[ν] (unitBallRpow f t)) z =
      ∑ α ∈ faaDiBrunoIndices ν,
        (faaDiBrunoCoeff α : ℂ) * (uCoeff t (∑ j, α j) : ℂ) *
          unitBallRpow f t z * (f z)⁻¹ ^ (∑ j, α j) *
            ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := by
  have hfun : unitBallRpow f t = fun x ↦ Complex.exp ((t : ℂ) * unitBallLog f x) :=
    funext (unitBallRpow_def f t)
  rw [hfun, iterate_radialDeriv_exp_mul_log hf (differentiableOn_unitBallLog hf hf_ne)
    (fun _ hw ↦ exp_unitBallLog hf hf_ne hw) hz t ν]

/-- **Faà di Bruno expansion of $R^\nu g$ for any holomorphic logarithm `g` of `f`.** For
holomorphic `f, g` on `unitBall n` satisfying `exp (g w) = f w` on `unitBall n`, `z ∈ unitBall n`,
and `1 ≤ ν`,
`(R^ν g)(z) = ∑_{α ∈ A_ν} b_α v(|α|) f(z)^{-|α|} ∏_j ((R^(j+1) f)(z))^(α_j)`. -/
theorem iterate_radialDeriv_log {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) {ν : ℕ} (hν : 1 ≤ ν) :
    (radialDeriv^[ν] g) z =
      ∑ α ∈ faaDiBrunoIndices ν,
        (faaDiBrunoCoeff α : ℂ) * (vCoeff (∑ j, α j) : ℂ) * (f z)⁻¹ ^ (∑ j, α j) *
          ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := by
  obtain ⟨V, hV_open, hzV, hEq⟩ := exists_open_eqOn_localLogBranch hg hexp hz
  have hslit : f z / Complex.exp (g z) ∈ Complex.slitPlane := by
    rw [← hexp z hz, div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane
  rw [iterate_radialDeriv_congr hV_open hEq ν hzV,
    iterate_radialDeriv_comp_faaDiBruno (isOpen_unitBall n) hf hz
      (analyticAt_localLogBranch hslit) ν]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [iteratedDeriv_localLogBranch hslit (one_le_sum_of_mem_faaDiBrunoIndices hν hα)]
  ring

/-- **Faà di Bruno expansion of $R^\nu(\mathrm{unitBallLog}\ f)$.** For holomorphic
nowhere-vanishing `f` on `unitBall n`, `z ∈ unitBall n`, and `1 ≤ ν`,
`(R^ν (unitBallLog f))(z) = ∑_{α ∈ A_ν} b_α v(|α|) f(z)^{-|α|} ∏_j ((R^(j+1) f)(z))^(α_j)`. -/
theorem iterate_radialDeriv_unitBallLog {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) {ν : ℕ} (hν : 1 ≤ ν) :
    (radialDeriv^[ν] (unitBallLog f)) z =
      ∑ α ∈ faaDiBrunoIndices ν,
        (faaDiBrunoCoeff α : ℂ) * (vCoeff (∑ j, α j) : ℂ) * (f z)⁻¹ ^ (∑ j, α j) *
          ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) :=
  iterate_radialDeriv_log hf (differentiableOn_unitBallLog hf hf_ne)
    (fun _ hw ↦ exp_unitBallLog hf hf_ne hw) hz hν

end RadialExpansions

/-! ### Auxiliary radial-derivative sums and linear-algebraic inversion -/

section InversionIdentity

/-- The auxiliary higher radial-derivative expression
$X_{f,i} h(z) = f(z)^{-i} \sum_{\nu=i}^m \binom{m}{\nu}
(\sum_{\alpha \in A_{\nu,i}} b_\alpha \prod_{j=0}^{\nu-1} (R^{j+1} f(z))^{\alpha_j})
(R^{m-\nu} h)(z)$. -/
noncomputable def radialDiffAux {n : ℕ} (m i : ℕ) (f h : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (f z)⁻¹ ^ i *
    ∑ ν ∈ Finset.Icc i m,
      (m.choose ν : ℂ) *
        (∑ α ∈ faaDiBrunoIndicesOfLen ν i,
          (faaDiBrunoCoeff α : ℂ) * ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j)) *
        (radialDeriv^[m - ν] h z)

theorem radialDiffAux_def {n : ℕ} (m i : ℕ) (f h : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDiffAux m i f h z =
      (f z)⁻¹ ^ i *
        ∑ ν ∈ Finset.Icc i m,
          (m.choose ν : ℂ) *
            (∑ α ∈ faaDiBrunoIndicesOfLen ν i,
              (faaDiBrunoCoeff α : ℂ) * ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j)) *
            (radialDeriv^[m - ν] h z) := by rw [radialDiffAux]

private lemma sum_Icc_Icc_swap (m : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ ν ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 ν, F ν i =
      ∑ i ∈ Finset.Icc 1 m, ∑ ν ∈ Finset.Icc i m, F ν i := by
  have h1 : ∀ ν ∈ Finset.Icc 1 m,
      ∑ i ∈ Finset.Icc 1 ν, F ν i = ∑ i ∈ Finset.Icc 1 m, if i ≤ ν then F ν i else 0 :=
    fun ν hν ↦ by
      rcases Finset.mem_Icc.mp hν with ⟨_, hνm⟩
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        fun _ _ ↦ rfl
  have h2 : ∀ i ∈ Finset.Icc 1 m,
      ∑ ν ∈ Finset.Icc 1 m, (if i ≤ ν then F ν i else 0) = ∑ ν ∈ Finset.Icc i m, F ν i :=
    fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext ν; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl h2

private lemma betaEntry_mul_pow_sub {w : ℂ} (hw : w ≠ 0) (i k : ℕ) :
    (betaEntry i k : ℂ) * w ^ (k - i) = (betaEntry i k : ℂ) * w ^ k * w⁻¹ ^ i := by
  by_cases hle : i ≤ k
  · have hpow : w ^ k * w⁻¹ ^ i = w ^ (k - i) := by
      conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hw, one_pow, mul_one]
    rw [mul_assoc, hpow]
  · rw [betaEntry_of_gt (Nat.lt_of_not_ge hle)]; simp

private lemma leibniz_sum_eq_sum_radialDiffAux {n : ℕ} (m : ℕ) (c : ℕ → ℂ)
    {F f h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hF : ∀ ν ∈ Finset.Icc 1 m,
      (radialDeriv^[ν] F) z =
        ∑ α ∈ faaDiBrunoIndices ν,
          (faaDiBrunoCoeff α : ℂ) * c (∑ j, α j) * (f z)⁻¹ ^ (∑ j, α j) *
            ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j)) :
    ∑ ν ∈ Finset.Icc 1 m, (m.choose ν : ℂ) * (radialDeriv^[ν] F z) * (radialDeriv^[m - ν] h z) =
      ∑ r ∈ Finset.Icc 1 m, c r * radialDiffAux m r f h z := by
  have hterm : ∀ ν ∈ Finset.Icc 1 m,
      (m.choose ν : ℂ) * (radialDeriv^[ν] F z) * (radialDeriv^[m - ν] h z) =
        ∑ r ∈ Finset.Icc 1 ν,
          c r * (f z)⁻¹ ^ r *
            ((m.choose ν : ℂ) *
              (∑ α ∈ faaDiBrunoIndicesOfLen ν r,
                (faaDiBrunoCoeff α : ℂ) * ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j)) *
              (radialDeriv^[m - ν] h z)) := fun ν hν ↦ by
    rw [hF ν hν, ← biUnion_faaDiBrunoIndicesOfLen (Finset.mem_Icc.mp hν).1,
      Finset.sum_biUnion (pairwiseDisjoint_faaDiBrunoIndicesOfLen ν),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [(mem_faaDiBrunoIndicesOfLen_iff.mp hα).2]; ring
  rw [Finset.sum_congr rfl hterm, sum_Icc_Icc_swap]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [radialDiffAux_def, ← mul_assoc, Finset.mul_sum]

private lemma leibniz_pow_eq_sum_radialDiffAux {n : ℕ} (m k : ℕ)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ∑ ν ∈ Finset.Icc 1 m,
        (m.choose ν : ℂ) * (radialDeriv^[ν] (fun x ↦ f x ^ k) z) * (radialDeriv^[m - ν] h z) =
      (f z) ^ k * ∑ i ∈ Finset.Icc 1 m, (betaEntry i k : ℂ) * radialDiffAux m i f h z := by
  have hpow_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ k) (f z) :=
    (differentiable_id.fun_pow k).analyticAt (f z)
  have hF : ∀ ν ∈ Finset.Icc 1 m,
      (radialDeriv^[ν] (fun x ↦ f x ^ k)) z =
        ∑ α ∈ faaDiBrunoIndices ν,
          (faaDiBrunoCoeff α : ℂ) * ((f z) ^ k * (betaEntry (∑ j, α j) k : ℂ)) *
            (f z)⁻¹ ^ (∑ j, α j) * ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := fun ν _ ↦ by
    change (radialDeriv^[ν] ((fun w : ℂ ↦ w ^ k) ∘ f)) z = _
    rw [iterate_radialDeriv_comp_faaDiBruno (isOpen_unitBall n) hf hz hpow_an ν]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [iteratedDeriv_pow_eq_betaEntry (∑ j, α j) k (f z), betaEntry_mul_pow_sub (hf_ne z hz)]
    ring
  rw [leibniz_sum_eq_sum_radialDiffAux m (fun r ↦ (f z) ^ k * (betaEntry r k : ℂ)) hF,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Linear-algebraic inversion identity for auxiliary higher radial derivatives.** For holomorphic
functions `f, h` on `unitBall n` with `f` nowhere zero on `unitBall n`, `z ∈ unitBall n`, and
`1 ≤ r ≤ m`, weighting the integer-power Leibniz sums by `invEntry k r / (f z) ^ k` recovers
`radialDiffAux m r f h z`. -/
theorem sum_invEntry_mul_leibniz_eq_radialDiffAux {n m r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ m)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ∑ k ∈ Finset.Icc 1 m,
        ((invEntry k r : ℂ) / (f z) ^ k) *
          ∑ ν ∈ Finset.Icc 1 m,
            (m.choose ν : ℂ) * (radialDeriv^[ν] (fun x ↦ f x ^ k) z) *
              (radialDeriv^[m - ν] h z) =
      radialDiffAux m r f h z := by
  have hstep : ∀ k ∈ Finset.Icc 1 m,
      ((invEntry k r : ℂ) / (f z) ^ k) *
          ∑ ν ∈ Finset.Icc 1 m,
            (m.choose ν : ℂ) * (radialDeriv^[ν] (fun x ↦ f x ^ k) z) *
              (radialDeriv^[m - ν] h z) =
        ∑ i ∈ Finset.Icc 1 m,
          ((betaEntry i k : ℂ) * (invEntry k r : ℂ)) * radialDiffAux m i f h z := fun k _ ↦ by
    rw [leibniz_pow_eq_sum_radialDiffAux m k hf hf_ne hz, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero k (hf_ne z hz)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have horth : ∀ i ∈ Finset.Icc 1 m,
      ∑ k ∈ Finset.Icc 1 m,
          ((betaEntry i k : ℂ) * (invEntry k r : ℂ)) * radialDiffAux m i f h z =
        if i = r then radialDiffAux m i f h z else 0 := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
    rw [← Finset.sum_mul]
    have hq := congr_arg (fun q : ℚ ↦ (q : ℂ)) (sum_betaEntry_mul_invEntry hi₁ hi₂ hr₁ hr₂)
    push_cast at hq
    rw [hq]; split_ifs <;> simp
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' (Finset.Icc 1 m) r]
  simp [Finset.mem_Icc.mpr ⟨hr₁, hr₂⟩]

end InversionIdentity

/-! ### Higher radial-derivative formulas for powers, reciprocals, and logarithms -/

section MainFormulas

private lemma iterate_radialDeriv_mul_sub {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f U) (hh : DifferentiableOn ℂ h U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) (m : ℕ) :
    (radialDeriv^[m] (fun x ↦ f x * h x)) z - f z * (radialDeriv^[m] h z) =
      ∑ ν ∈ Finset.Icc 1 m,
        (m.choose ν : ℂ) * (radialDeriv^[ν] f z) * (radialDeriv^[m - ν] h z) := by
  rw [iterate_radialDeriv_mul hU hf hh hz m, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
    Nat.sub_zero, add_sub_cancel_right]
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp,
    Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [add_comm 1 ν]

private lemma iterate_radialDeriv_mul_sub_of_faaDiBruno {n : ℕ} (m : ℕ) (c : ℕ → ℂ)
    {F f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hFd : DifferentiableOn ℂ F (unitBall n)) (hf : DifferentiableOn ℂ f (unitBall n))
    (hh : DifferentiableOn ℂ h (unitBall n)) (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n)
    (hF : ∀ ν ∈ Finset.Icc 1 m,
      (radialDeriv^[ν] F) z =
        ∑ α ∈ faaDiBrunoIndices ν,
          (faaDiBrunoCoeff α : ℂ) * c (∑ j, α j) * (f z)⁻¹ ^ (∑ j, α j) *
            ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j)) :
    (radialDeriv^[m] (fun x ↦ F x * h x)) z - F z * (radialDeriv^[m] h z) =
      ∑ k ∈ Finset.Icc 1 m,
        ((∑ r ∈ Finset.Icc 1 m, c r * (invEntry k r : ℂ)) / (f z) ^ k) *
          ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z - (f z) ^ k * (radialDeriv^[m] h z)) := by
  rw [iterate_radialDeriv_mul_sub (isOpen_unitBall n) hFd hh hz m,
    leibniz_sum_eq_sum_radialDiffAux m c hF]
  have hinv : ∀ r ∈ Finset.Icc 1 m,
      c r * radialDiffAux m r f h z =
        ∑ k ∈ Finset.Icc 1 m,
          (c r * (invEntry k r : ℂ) / (f z) ^ k) *
            ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
              (f z) ^ k * (radialDeriv^[m] h z)) := fun r hr ↦ by
    rcases Finset.mem_Icc.mp hr with ⟨hr₁, hr₂⟩
    rw [← sum_invEntry_mul_leibniz_eq_radialDiffAux hr₁ hr₂ hf hf_ne hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← iterate_radialDeriv_mul_sub (isOpen_unitBall n) (hf.fun_pow k) hh hz m]; ring
  rw [Finset.sum_congr rfl hinv, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← Finset.sum_div]

/-- **Explicit higher radial-derivative formula for real powers with an arbitrary logarithm
branch.** For `m : ℕ`, `t : ℝ`, holomorphic `f, g, h` on `unitBall n` with `exp (g w) = f w` on
`unitBall n`, and `z ∈ unitBall n`,
`(R^m (e^{t g} h))(z) - e^{t g(z)} (R^m h)(z) = e^{t g(z)} ∑_{k=1}^m (ρ_k / f(z)^k)
((R^m (f^k h))(z) - f(z)^k (R^m h)(z))`. -/
theorem iterate_radialDeriv_exp_mul_log_mul_sub {n : ℕ} (m : ℕ) (t : ℝ)
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    (hh : DifferentiableOn ℂ h (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ Complex.exp ((t : ℂ) * g x) * h x)) z -
        Complex.exp ((t : ℂ) * g z) * (radialDeriv^[m] h z) =
      Complex.exp ((t : ℂ) * g z) *
        ∑ k ∈ Finset.Icc 1 m,
          ((powMultiplierCoeff m t k : ℂ) / (f z) ^ k) *
            ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
              (f z) ^ k * (radialDeriv^[m] h z)) := by
  have hE_diff : DifferentiableOn ℂ (fun x ↦ Complex.exp ((t : ℂ) * g x)) (unitBall n) :=
    fun w hw ↦ ((hg w hw).const_mul (t : ℂ)).cexp
  have hf_ne : ∀ w ∈ unitBall n, f w ≠ 0 := fun w hw ↦ hexp w hw ▸ Complex.exp_ne_zero (g w)
  have hF : ∀ ν ∈ Finset.Icc 1 m,
      (radialDeriv^[ν] (fun x ↦ Complex.exp ((t : ℂ) * g x))) z =
        ∑ α ∈ faaDiBrunoIndices ν,
          (faaDiBrunoCoeff α : ℂ) * (Complex.exp ((t : ℂ) * g z) * (uCoeff t (∑ j, α j) : ℂ)) *
            (f z)⁻¹ ^ (∑ j, α j) * ∏ j : Fin ν, (radialDeriv^[j.1 + 1] f z) ^ (α j) := fun ν _ ↦ by
    rw [iterate_radialDeriv_exp_mul_log hf hg hexp hz t ν]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [iterate_radialDeriv_mul_sub_of_faaDiBruno m
    (fun r ↦ Complex.exp ((t : ℂ) * g z) * (uCoeff t r : ℂ)) hE_diff hf hh hf_ne hz hF,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : ∑ r ∈ Finset.Icc 1 m,
      Complex.exp ((t : ℂ) * g z) * (uCoeff t r : ℂ) * (invEntry k r : ℂ) =
      Complex.exp ((t : ℂ) * g z) * (powMultiplierCoeff m t k : ℂ) := by
    rw [powMultiplierCoeff_def, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hcoeff]; ring

/-- **Explicit higher radial-derivative formula for `unitBallRpow f t`.** For `m : ℕ`, `t : ℝ`,
holomorphic `f, h` on `unitBall n` with `f` nowhere zero on `unitBall n`, and `z ∈ unitBall n`,
`(R^m (f^t h))(z) - f^t(z) (R^m h)(z) = f^t(z) ∑_{k=1}^m (ρ_k / f(z)^k)
((R^m (f^k h))(z) - f(z)^k (R^m h)(z))`. -/
theorem iterate_radialDeriv_unitBallRpow_mul_sub {n : ℕ} (m : ℕ) (t : ℝ)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hh : DifferentiableOn ℂ h (unitBall n))
    (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ unitBallRpow f t x * h x)) z -
        unitBallRpow f t z * (radialDeriv^[m] h z) =
      unitBallRpow f t z *
        ∑ k ∈ Finset.Icc 1 m,
          ((powMultiplierCoeff m t k : ℂ) / (f z) ^ k) *
            ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
              (f z) ^ k * (radialDeriv^[m] h z)) := by
  simpa only [← unitBallRpow_def] using
    iterate_radialDeriv_exp_mul_log_mul_sub m t hf (differentiableOn_unitBallLog hf hf_ne) hh
      (fun _ hw ↦ exp_unitBallLog hf hf_ne hw) hz

/-- **Universal higher radial-derivative formula for real powers on `unitBall n`.** For every
`n m : ℕ` and `t : ℝ`, there exist real coefficients `ρ : ℕ → ℝ` (independent of `f` and `h`)
expressing `(R^m (f^t h)) - f^t (R^m h)` in terms of `f^t f^{-k} (R^m (f^k h) - f^k (R^m h))`
for all holomorphic `f, h` on `unitBall n` with `f` nowhere zero. -/
theorem exists_radialDeriv_rpow_formula (n m : ℕ) (t : ℝ) :
    ∃ ρ : ℕ → ℝ,
      ∀ f h : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ f (unitBall n) →
        DifferentiableOn ℂ h (unitBall n) →
        (∀ w ∈ unitBall n, f w ≠ 0) →
        ∀ z ∈ unitBall n,
          (radialDeriv^[m] (fun x ↦ unitBallRpow f t x * h x)) z -
              unitBallRpow f t z * (radialDeriv^[m] h z) =
            unitBallRpow f t z *
              ∑ k ∈ Finset.Icc 1 m,
                ((ρ k : ℂ) / (f z) ^ k) *
                  ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
                    (f z) ^ k * (radialDeriv^[m] h z)) :=
  ⟨powMultiplierCoeff m t, fun _ _ hf hh hf_ne _ hz ↦
    iterate_radialDeriv_unitBallRpow_mul_sub m t hf hh hf_ne hz⟩

/-- **Rearranged higher radial-derivative identity for `unitBallRpow f t`.** For `m : ℕ`, `t : ℝ`,
holomorphic `f, h` on `unitBall n` with `f` nowhere zero on `unitBall n`, and `z ∈ unitBall n`,
`(R^m (f^t h))(z) = (1 - ∑_{k=1}^m ρ_k) f^t(z) (R^m h)(z) +
∑_{k=1}^m ρ_k f^{t-k}(z) (R^m (f^k h))(z)`. -/
theorem iterate_radialDeriv_unitBallRpow_mul_eq_sum {n : ℕ} (m : ℕ) (t : ℝ)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hh : DifferentiableOn ℂ h (unitBall n))
    (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ unitBallRpow f t x * h x)) z =
      (1 - ∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m t k : ℂ)) *
          unitBallRpow f t z * (radialDeriv^[m] h z) +
        ∑ k ∈ Finset.Icc 1 m,
          (powMultiplierCoeff m t k : ℂ) * unitBallRpow f (t - k) z *
            (radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z := by
  have hsub := iterate_radialDeriv_unitBallRpow_mul_sub m t hf hh hf_ne hz
  have hexpand :
      unitBallRpow f t z *
          ∑ k ∈ Finset.Icc 1 m,
            ((powMultiplierCoeff m t k : ℂ) / (f z) ^ k) *
              ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
                (f z) ^ k * (radialDeriv^[m] h z)) =
        (∑ k ∈ Finset.Icc 1 m,
            (powMultiplierCoeff m t k : ℂ) * unitBallRpow f (t - k) z *
              (radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z) -
          (∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m t k : ℂ)) *
            unitBallRpow f t z * (radialDeriv^[m] h z) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [unitBallRpow_sub, unitBallRpow_natCast hf hf_ne k hz]
    have hpow0 : (f z) ^ k ≠ 0 := pow_ne_zero k (hf_ne z hz)
    field_simp [hpow0]
  rw [hexpand] at hsub
  linear_combination hsub

/-- **Cao–He–Zhu reciprocal higher radial-derivative formula.** For `m : ℕ`, holomorphic `f, h`
on `unitBall n` with `f` nowhere zero on `unitBall n`, and `z ∈ unitBall n`,
`(R^m (f⁻¹ h))(z) = ∑_{k=0}^m (-1)^{m-k} \binom{m+1}{k} f(z)^{-(m-k+1)} (R^m (f^{m-k} h))(z)`. -/
theorem iterate_radialDeriv_inv_mul {n : ℕ} (m : ℕ) {f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hh : DifferentiableOn ℂ h (unitBall n))
    (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ (f x)⁻¹ * h x)) z =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (m - k) * ((m + 1).choose k : ℂ) * ((f z) ^ (m - k + 1))⁻¹ *
          (radialDeriv^[m] (fun x ↦ f x ^ (m - k) * h x)) z := by
  have hcongr : Set.EqOn (fun x ↦ (f x)⁻¹ * h x) (fun x ↦ unitBallRpow f (-1) x * h x)
      (unitBall n) := fun x hx ↦ by dsimp only; rw [unitBallRpow_neg_one hf hf_ne hx]
  rw [iterate_radialDeriv_congr (isOpen_unitBall n) hcongr m hz,
    iterate_radialDeriv_unitBallRpow_mul_eq_sum m (-1 : ℝ) hf hh hf_ne hz,
    Finset.sum_range_succ, add_comm]
  congr 1
  · have hbij :
        ∑ j ∈ Finset.Icc 1 m,
            (powMultiplierCoeff m (-1 : ℝ) j : ℂ) * unitBallRpow f (-1 - j) z *
              (radialDeriv^[m] (fun x ↦ f x ^ j * h x)) z =
          ∑ k ∈ Finset.range m,
            (powMultiplierCoeff m (-1 : ℝ) (m - k) : ℂ) * unitBallRpow f (-1 - (m - k : ℕ)) z *
              (radialDeriv^[m] (fun x ↦ f x ^ (m - k) * h x)) z := by
      symm
      refine Finset.sum_nbij (fun k ↦ m - k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂
          dsimp only at heq; omega)
        (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hj₁, hj₂⟩
          exact ⟨m - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hcoeff : (powMultiplierCoeff m (-1 : ℝ) (m - k) : ℂ) =
        (-1 : ℂ) ^ (m - k) * ((m + 1).choose k : ℂ) := by
      rw [powMultiplierCoeff_neg_one (by omega) (by omega),
        show m - k + 1 = (m + 1) - k by omega, Nat.choose_symm (by omega : k ≤ m + 1)]
      push_cast; rfl
    have hrpow : unitBallRpow f (-1 - ((m - k : ℕ) : ℝ)) z = ((f z) ^ (m - k + 1))⁻¹ := by
      rw [unitBallRpow_sub, unitBallRpow_neg_one hf hf_ne hz,
        unitBallRpow_natCast hf hf_ne (m - k) hz, div_eq_mul_inv, pow_succ', mul_inv]
    rw [hcoeff, hrpow]
  · have hrho0 : 1 - ∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m (-1 : ℝ) k : ℂ) =
        ((m + 1 : ℕ) : ℂ) := by
      have h := congr_arg (fun r : ℝ ↦ (r : ℂ)) (one_sub_sum_powMultiplierCoeff_neg_one m)
      simpa [Nat.cast_add, Nat.cast_one] using h
    rw [hrho0, unitBallRpow_neg_one hf hf_ne hz, Nat.sub_self, zero_add, pow_zero, pow_one,
      one_mul, Nat.choose_succ_self_right]
    simp only [pow_zero, one_mul]

/-- **Explicit higher radial-derivative formula for any holomorphic logarithm branch.** For
`m : ℕ`, holomorphic `f, g, h` on `unitBall n` with `exp (g w) = f w` on `unitBall n`, and
`z ∈ unitBall n`,
`(R^m (g h))(z) - g(z) (R^m h)(z) = ∑_{k=1}^m (a_k / f(z)^k)
((R^m (f^k h))(z) - f(z)^k (R^m h)(z))`. -/
theorem iterate_radialDeriv_log_mul_sub {n : ℕ} (m : ℕ)
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    (hh : DifferentiableOn ℂ h (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ g x * h x)) z - g z * (radialDeriv^[m] h z) =
      ∑ k ∈ Finset.Icc 1 m,
        ((logMultiplierCoeff m k : ℂ) / (f z) ^ k) *
          ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z - (f z) ^ k * (radialDeriv^[m] h z)) := by
  have hf_ne : ∀ w ∈ unitBall n, f w ≠ 0 := fun w hw ↦ hexp w hw ▸ Complex.exp_ne_zero (g w)
  rw [iterate_radialDeriv_mul_sub_of_faaDiBruno m (fun r ↦ (vCoeff r : ℂ)) hg hf hh hf_ne hz
    (fun ν hν ↦ iterate_radialDeriv_log hf hg hexp hz (Finset.mem_Icc.mp hν).1)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [logMultiplierCoeff_def]; push_cast; rfl

/-- **Explicit higher radial-derivative formula for `unitBallLog f`.** For `m : ℕ`, holomorphic
`f, h` on `unitBall n` with `f` nowhere zero on `unitBall n`, and `z ∈ unitBall n`,
`(R^m ((unitBallLog f) h))(z) - (unitBallLog f)(z) (R^m h)(z) = ∑_{k=1}^m (a_k / f(z)^k)
((R^m (f^k h))(z) - f(z)^k (R^m h)(z))`. -/
theorem iterate_radialDeriv_unitBallLog_mul_sub {n : ℕ} (m : ℕ)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hh : DifferentiableOn ℂ h (unitBall n))
    (hf_ne : ∀ w ∈ unitBall n, f w ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ unitBallLog f x * h x)) z -
        unitBallLog f z * (radialDeriv^[m] h z) =
      ∑ k ∈ Finset.Icc 1 m,
        ((logMultiplierCoeff m k : ℂ) / (f z) ^ k) *
          ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z - (f z) ^ k * (radialDeriv^[m] h z)) :=
  iterate_radialDeriv_log_mul_sub m hf (differentiableOn_unitBallLog hf hf_ne) hh
    (fun _ hw ↦ exp_unitBallLog hf hf_ne hw) hz

/-- **Universal higher radial-derivative formula for holomorphic logarithms on `unitBall n`.** For
every `n m : ℕ`, there exist rational coefficients `a : ℕ → ℚ` (independent of `f, g, h`)
expressing `(R^m (g h)) - g (R^m h)` in terms of `f^{-k} (R^m (f^k h) - f^k (R^m h))` for all
holomorphic `f, g, h` on `unitBall n` satisfying `exp (g w) = f w`. -/
theorem exists_radialDeriv_log_formula (n m : ℕ) :
    ∃ a : ℕ → ℚ,
      ∀ f g h : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ f (unitBall n) →
        DifferentiableOn ℂ g (unitBall n) →
        DifferentiableOn ℂ h (unitBall n) →
        (∀ w ∈ unitBall n, Complex.exp (g w) = f w) →
        ∀ z ∈ unitBall n,
          (radialDeriv^[m] (fun x ↦ g x * h x)) z - g z * (radialDeriv^[m] h z) =
            ∑ k ∈ Finset.Icc 1 m,
              ((a k : ℂ) / (f z) ^ k) *
                ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
                  (f z) ^ k * (radialDeriv^[m] h z)) :=
  ⟨logMultiplierCoeff m, fun _ _ _ hf hg hh hexp _ hz ↦
    iterate_radialDeriv_log_mul_sub m hf hg hh hexp hz⟩

/-- **Rearranged higher radial-derivative identity for any holomorphic logarithm branch.** For
`m : ℕ`, holomorphic `f, g, h` on `unitBall n` with `exp (g w) = f w` on `unitBall n`, and
`z ∈ unitBall n`,
`(R^m (g h))(z) = g(z) (R^m h)(z) + (-(∑_{k=1}^m a_k)) (R^m h)(z) +
∑_{k=1}^m a_k f(z)^{-k} (R^m (f^k h))(z)`. -/
theorem iterate_radialDeriv_log_mul_eq_sum {n : ℕ} (m : ℕ)
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    (hh : DifferentiableOn ℂ h (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ g x * h x)) z =
      g z * (radialDeriv^[m] h z) +
        (-(∑ k ∈ Finset.Icc 1 m, (logMultiplierCoeff m k : ℂ))) * (radialDeriv^[m] h z) +
        ∑ k ∈ Finset.Icc 1 m,
          (logMultiplierCoeff m k : ℂ) * ((f z) ^ k)⁻¹ *
            (radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z := by
  have hsub := iterate_radialDeriv_log_mul_sub m hf hg hh hexp hz
  have hfz : f z ≠ 0 := hexp z hz ▸ Complex.exp_ne_zero (g z)
  have hexpand :
      ∑ k ∈ Finset.Icc 1 m,
          ((logMultiplierCoeff m k : ℂ) / (f z) ^ k) *
            ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z -
              (f z) ^ k * (radialDeriv^[m] h z)) =
        (∑ k ∈ Finset.Icc 1 m,
            (logMultiplierCoeff m k : ℂ) * ((f z) ^ k)⁻¹ *
              (radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z) -
          (∑ k ∈ Finset.Icc 1 m, (logMultiplierCoeff m k : ℂ)) * (radialDeriv^[m] h z) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow0 : (f z) ^ k ≠ 0 := pow_ne_zero k hfz
    field_simp [hpow0]
  rw [hexpand] at hsub
  linear_combination hsub

end MainFormulas

end Papers.arxiv_2405_14401
