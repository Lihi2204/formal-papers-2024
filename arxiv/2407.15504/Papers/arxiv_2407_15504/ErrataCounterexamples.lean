module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v2), https://arxiv.org/abs/2407.15504v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15504.QueryAware

import Mathlib.Tactic

/-!
# Primal LP Candidate-Set Counterexamples (Propositions 1 and 2)

Compiling counterexamples on `BoundedTokenSeq` demonstrating the two candidate-set specification
discrepancies in Propositions 1 and 2 of `arXiv:2407.15504v2` (`sections/rate_dist.tex`).

## Main declarations

* **Literal Proposition 1 strict-shorter primal LP and counterexamples**: `strictShorterDistVec`,
  `strictShorterRateVec`, `strictShorterPrimalLPEReal`, `strictShorterPrimalLPEReal_def`,
  `IsStrictShorterLPFeasible`, `strictShorterPrimalLP`, `strictShorterPrimalLP_def`,
  `erratum_prop1_empty_len1`, `erratum_prop1_strictShorter_counterexample`.
* **Literal Proposition 2 length-at-most primal LPs and counterexamples**: `leLenAvgDistVec`,
  `leLenAvgRateVec`, `leLenAvgPrimalLP`, `leLenAvgPrimalLP_def`, `leLenCondDistVec`,
  `leLenCondRateVec`, `leLenCondPrimalLP`, `leLenCondPrimalLP_def`,
  `erratum_prop2_leLen_counterexample`, `erratum_prop2_leLen_logLoss_counterexample`.

## Source correspondence

* Section 3.2 Proposition 1 (`sections/rate_dist.tex`) and Section 3.3
  Proposition 2 (`sections/rate_dist.tex`): `strictShorterPrimalLPEReal`,
  `strictShorterPrimalLP`, `erratum_prop1_empty_len1`,
  `erratum_prop1_strictShorter_counterexample`, `leLenAvgPrimalLP`, `leLenCondPrimalLP`,
  `erratum_prop2_leLen_counterexample`, `erratum_prop2_leLen_logLoss_counterexample`.

## Formalization Notes

* Section 3.2 Proposition 1 (`sections/rate_dist.tex`): defines `\calM_x` as
  prompts of length strictly less than `\len(x)`, which is empty when `\len(x) = 1`
  (`erratum_prop1_empty_len1`) and excludes the identity candidate `x` even when all prompts in the
  support have length `4` (`erratum_prop1_strictShorter_counterexample`).
* Section 3.3 Proposition 2 (`sections/rate_dist.tex`): defines `\calM_x`
  as prompts of length at most `\len(x)`, admitting equal-length prompts `m ≠ x` forbidden for
  valid compressors (`erratum_prop2_leLen_logLoss_counterexample` under literal `\distlog` on a
  full-support LLM, and `erratum_prop2_leLen_counterexample` under `\distacc`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2407_15504

private lemma sum_pure_mul {α : Type*} [Fintype α] (a : α) (g : α → ℝ) :
    ∑ m : α, (PMF.pure a m).toReal * g m = g a := by
  classical
  exact (Fintype.sum_eq_single a fun m hm ↦ by simp [PMF.pure_apply, hm]).trans (by simp)

private lemma sum_swap_comp {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P : PMF (X × Q × Y)) (comp : X → PMF X) (f : X → Q → Y → X → ℝ) :
    ∑ x : X, ∑ m : X, (comp x m).toReal * ∑ q : Q, ∑ y : Y, (P (x, q, y)).toReal * f x q y m =
      ∑ x : X, ∑ q : Q, ∑ y : Y, (P (x, q, y)).toReal * ∑ m : X, (comp x m).toReal * f x q y m := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring

/-! ### Primal LP candidate-set counterexamples (Propositions 1 and 2) -/

section PrimalLPErrata

/-- Expected distortion vector indexed by prompt `x` and strictly shorter candidate `m`. -/
noncomputable def strictShorterDistVec {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (x : X) (m : strictShorterPrompts len x) : ℝ :=
  ∑ q : Q, ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m.1 q)

/-- Expected compression rate vector indexed by prompt `x` and strictly shorter candidate `m`. -/
noncomputable def strictShorterRateVec {X Q Y : Type*}
    [Fintype X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (x : X)
    (m : strictShorterPrompts len x) : ℝ :=
  (marginalX P_XQY x).toReal * ((len m.1 : ℝ) / (len x : ℝ))

/-- Extended real-valued query-agnostic primal LP restricted to strictly shorter candidate prompts
`strictShorterPrompts len x`. -/
noncomputable def strictShorterPrimalLPEReal {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : EReal :=
  separableLPValEReal (strictShorterDistVec len P_XQY llm d)
    (strictShorterRateVec len P_XQY) R

theorem strictShorterPrimalLPEReal_def {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    strictShorterPrimalLPEReal len P_XQY llm d R =
      separableLPValEReal (strictShorterDistVec len P_XQY llm d)
        (strictShorterRateVec len P_XQY) R :=
  rfl

/-- Feasibility for the strict-shorter primal LP enforcing the simplex constraint on every
prompt `x` whose `strictShorterPrompts len x` candidate set is nonempty. -/
def IsStrictShorterLPFeasible {X : Type*} [Fintype X] (len : X → ℕ)
    (r : ∀ x : X, strictShorterPrompts len x → ℝ) (R : ℝ)
    (z : ∀ x : X, strictShorterPrompts len x → ℝ) : Prop :=
  (∀ x m, 0 ≤ z x m) ∧
  (∀ x, (strictShorterPrompts len x).Nonempty → ∑ m, z x m = 1) ∧
  (∑ x, ∑ m, r x m * z x m ≤ R)

/-- Real-valued strict-shorter primal LP over `{m : X // m ∈ strictShorterPrompts len x}`
when nonempty. -/
noncomputable def strictShorterPrimalLP {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z,
    IsStrictShorterLPFeasible len (strictShorterRateVec len P_XQY) R z ∧
    separableLPObj (strictShorterDistVec len P_XQY llm d) z = v}

theorem strictShorterPrimalLP_def {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    strictShorterPrimalLP len P_XQY llm d R =
      sInf {v : ℝ | ∃ z,
        IsStrictShorterLPFeasible len (strictShorterRateVec len P_XQY) R z ∧
        separableLPObj (strictShorterDistVec len P_XQY llm d) z = v} :=
  rfl

private lemma zeroOneLoss_pure {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y] (y y' : Y) :
    zeroOneLoss y (PMF.pure y') = if y = y' then 0 else 1 := by
  have hmax : argmaxPMF (PMF.pure y') = y' := by
    by_contra hne
    have hspec := argmaxPMF_spec (PMF.pure y') y'
    have h0 : (PMF.pure y' (argmaxPMF (PMF.pure y'))).toReal = 0 := by simp [PMF.pure_apply, hne]
    have h1 : (PMF.pure y' y').toReal = 1 := by simp
    linarith
  rw [zeroOneLoss_def, hmax]

private lemma sum_pure_prod_eq {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (x₀ : X) (q₀ : Q) (y₀ : Y) (f : X → Q → Y → ℝ) :
    ∑ x : X, ∑ q : Q, ∑ y : Y, ((PMF.pure (x₀, q₀, y₀)) (x, q, y)).toReal * f x q y =
      f x₀ q₀ y₀ := by
  classical
  refine (Fintype.sum_eq_single x₀ fun x hx ↦
    Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [PMF.pure_apply, hx]).trans ?_
  refine (Fintype.sum_eq_single q₀ fun q hq ↦
    Finset.sum_eq_zero fun y _ ↦ by simp [PMF.pure_apply, hq]).trans ?_
  exact (Fintype.sum_eq_single y₀ fun y hy ↦ by simp [PMF.pure_apply, hy]).trans (by simp)

private lemma sum_subtype_indicator_eq_one {X : Type*} [DecidableEq X]
    {S : Finset X} (a : X) (ha : a ∈ S) :
    (∑ m : S, if m.1 = a then (1 : ℝ) else 0) = 1 :=
  (Fintype.sum_eq_single ⟨a, ha⟩ fun _ hm ↦ by simp [Subtype.val_injective.ne hm]).trans
    (by simp)

private lemma separableLPVal_eq_zero_of_witness {I : Type*} {M : I → Type*}
    [Fintype I] [∀ i, Fintype (M i)]
    (c : ∀ i, M i → ℝ) (r : ∀ i, M i → ℝ) (R : ℝ)
    (hc : ∀ i m, 0 ≤ c i m) (z₀ : ∀ i, M i → ℝ)
    (hz₀ : IsSeparableLPFeasible r R z₀) (hobj : separableLPObj c z₀ = 0) :
    separableLPVal c r R = 0 := by
  rw [separableLPVal_def]
  set S : Set ℝ := {v : ℝ | ∃ z, IsSeparableLPFeasible r R z ∧ separableLPObj c z = v}
  have hbdd : BddBelow S := ⟨0, fun v ⟨z, hz, hv⟩ ↦ hv ▸ (by
    rw [separableLPObj_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hc i m) (hz.1 i m))⟩
  refine le_antisymm (csInf_le hbdd ⟨z₀, hz₀, hobj⟩) (le_csInf ⟨0, z₀, hz₀, hobj⟩ ?_)
  rintro v ⟨z, hz, rfl⟩; rw [separableLPObj_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (hc i m) (hz.1 i m)

private lemma csInf_eq_const_of_witness {S : Set ℝ} {c : ℝ} (hmem : c ∈ S)
    (hge : ∀ v ∈ S, c ≤ v) : sInf S = c :=
  le_antisymm (csInf_le ⟨c, hge⟩ hmem) (le_csInf ⟨c, hmem⟩ hge)

private lemma csInf_eq_one_of_witness {S : Set ℝ} (hmem : (1 : ℝ) ∈ S)
    (hge : ∀ v ∈ S, 1 ≤ v) : sInf S = 1 :=
  csInf_eq_const_of_witness hmem hge

/-- Counterexample to the strict-shorter candidate-set LP formulation (`{m | len m < len x}`) on
`BoundedTokenSeq Bool 2`: for the length-1 prompt `x₁ = [true]`, `strictShorterPrompts` is
empty, making the strict-shorter primal LP infeasible (`⊤`) at `R = 1` whereas the operational
extended-real distortion-rate value is `0`. -/
theorem erratum_prop1_empty_len1 :
    let x₁ : BoundedTokenSeq Bool 2 := ⟨[true], Nat.zero_lt_succ 0, Nat.le_succ 1⟩
    let P_XQY : PMF (BoundedTokenSeq Bool 2 × Fin 2 × Fin 2) := PMF.pure (x₁, 0, 0)
    let llm : BoundedTokenSeq Bool 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
    strictShorterPrompts BoundedTokenSeq.len x₁ = ∅ ∧
      strictShorterPrimalLPEReal BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = ⊤ ∧
      distortionRateEReal BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 0 := by
  intro x₁ P_XQY llm
  have hempty : strictShorterPrompts BoundedTokenSeq.len x₁ = ∅ := by
    ext m; simp only [mem_strictShorterPrompts, Finset.notMem_empty, iff_false, not_lt]
    exact m.len_pos
  refine ⟨hempty, ?_, ?_⟩
  · rw [strictShorterPrimalLPEReal_def, separableLPValEReal_def]
    have hisEmpty : IsEmpty
        {z // IsSeparableLPFeasible (strictShorterRateVec BoundedTokenSeq.len P_XQY) 1 z} := by
      refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
      have h1 := hz.2.1 x₁
      have huniv :
          (Finset.univ : Finset (strictShorterPrompts BoundedTokenSeq.len x₁)) = ∅ := by
        ext ⟨m, hm⟩; rw [hempty] at hm; simp at hm
      rw [huniv, Finset.sum_empty] at h1; norm_num at h1
    exact iInf_of_empty _
  · rw [distortionRateEReal_def]
    refine le_antisymm ?_ (le_iInf fun ⟨comp, _, _⟩ ↦ EReal.coe_nonneg.mpr ?_)
    · refine iInf_le_of_le ⟨identityCompressor (BoundedTokenSeq Bool 2),
        isCompressor_identityCompressor BoundedTokenSeq.len,
        (compressorRate_identityCompressor BoundedTokenSeq.len P_XQY
          BoundedTokenSeq.len_pos).le⟩ ?_
      have hdist0 : compressorDistortion P_XQY llm zeroOneLoss
          (identityCompressor (BoundedTokenSeq Bool 2)) = 0 := by
        rw [compressorDistortion_eq_sum, sum_swap_comp, sum_pure_prod_eq]
        simp only [identityCompressor_apply]; rw [sum_pure_mul, zeroOneLoss_pure]; simp
      rw [hdist0, EReal.coe_zero]
    · rw [compressorDistortion_def]
      exact Finset.sum_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _)

/-- Counterexample to the strict-shorter candidate-set LP formulation (`{m | len m < len x}`) on
`BoundedTokenSeq Bool 4`: when `P_XQY` is supported on a length-4 prompt `x₀` whose strictly
shorter candidate set is nonempty, excluding `x₀` from the candidate set forces
`strictShorterPrimalLP` to equal `1` at `R = 1` whereas `distortionRate` equals `0`. -/
theorem erratum_prop1_strictShorter_counterexample :
    let x₀ : BoundedTokenSeq Bool 4 :=
      ⟨[true, true, true, true], Nat.zero_lt_succ 3, le_rfl⟩
    let P_XQY : PMF (BoundedTokenSeq Bool 4 × Fin 2 × Fin 2) := PMF.pure (x₀, 0, 0)
    let llm : BoundedTokenSeq Bool 4 → Fin 2 → PMF (Fin 2) :=
      fun m _ ↦ if m = x₀ then PMF.pure 0 else PMF.pure 1
    distortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 0 ∧
      strictShorterPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 1 ∧
      distortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 ≠
        strictShorterPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 := by
  classical
  intro x₀ P_XQY llm
  have hdist_id : compressorDistortion P_XQY llm zeroOneLoss
      (identityCompressor (BoundedTokenSeq Bool 4)) = 0 := by
    rw [compressorDistortion_eq_sum, sum_swap_comp, sum_pure_prod_eq]
    simp only [identityCompressor_apply]; rw [sum_pure_mul]; simp [llm, zeroOneLoss_pure]
  have hdr0 : distortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 0 := by
    rw [distortionRate_def]
    have hmem : (0 : ℝ) ∈ {D : ℝ | ∃ comp, IsCompressor BoundedTokenSeq.len comp ∧
        compressorRate BoundedTokenSeq.len P_XQY comp ≤ 1 ∧
        compressorDistortion P_XQY llm zeroOneLoss comp = D} :=
      ⟨identityCompressor _, isCompressor_identityCompressor _,
        (compressorRate_identityCompressor _ _ BoundedTokenSeq.len_pos).le, hdist_id⟩
    have hge : ∀ D ∈ {D : ℝ | ∃ comp, IsCompressor BoundedTokenSeq.len comp ∧
        compressorRate BoundedTokenSeq.len P_XQY comp ≤ 1 ∧
        compressorDistortion P_XQY llm zeroOneLoss comp = D}, 0 ≤ D := by
      rintro D ⟨comp, _, _, rfl⟩; rw [compressorDistortion_def]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _)
    exact le_antisymm (csInf_le ⟨0, hge⟩ hmem) (le_csInf ⟨0, hmem⟩ hge)
  let x₁ : BoundedTokenSeq Bool 4 := ⟨[true], Nat.zero_lt_succ 0, by decide⟩
  have hx₁ : x₁ ∈ strictShorterPrompts BoundedTokenSeq.len x₀ :=
    (mem_strictShorterPrompts BoundedTokenSeq.len x₀ x₁).mpr (by decide)
  have hx₀_ne : (strictShorterPrompts BoundedTokenSeq.len x₀).Nonempty := ⟨x₁, hx₁⟩
  let z₀ : ∀ x : BoundedTokenSeq Bool 4, strictShorterPrompts BoundedTokenSeq.len x → ℝ :=
    fun x m ↦ if h : (strictShorterPrompts BoundedTokenSeq.len x).Nonempty then
      if m.1 = h.choose then 1 else 0 else 0
  have hz₀_feas : IsStrictShorterLPFeasible BoundedTokenSeq.len
      (strictShorterRateVec BoundedTokenSeq.len P_XQY) 1 z₀ := by
    refine ⟨fun x m ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · dsimp only [z₀]; split_ifs <;> norm_num
    · simp only [z₀, dite_eq_left_of_eq_true (eq_true hx)]
      exact sum_subtype_indicator_eq_one hx.choose hx.choose_spec
    · refine (Fintype.sum_eq_single x₀ fun x hx ↦ Finset.sum_eq_zero fun m _ ↦ ?_).trans_le ?_
      · have hmX : (marginalX P_XQY x).toReal = 0 := by
          rw [marginalX_apply]
          have h0 : ∑ q : Fin 2, ∑ y : Fin 2, P_XQY (x, q, y) = 0 :=
            Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun y _ ↦ by
              simp [P_XQY, PMF.pure_apply, hx]
          rw [h0, ENNReal.toReal_zero]
        rw [strictShorterRateVec, hmX, zero_mul, zero_mul]
      · simp only [z₀, dite_eq_left_of_eq_true (eq_true hx₀_ne)]
        refine (Fintype.sum_eq_single ⟨hx₀_ne.choose, hx₀_ne.choose_spec⟩
          fun m hm ↦ by simp [Subtype.val_injective.ne hm]).trans_le ?_
        simp only [↓reduceIte, mul_one, strictShorterRateVec]
        have hmX0 : (marginalX P_XQY x₀).toReal = 1 := by
          have hsum : marginalX P_XQY x₀ = 1 := by
            rw [marginalX_apply]
            refine (Fintype.sum_eq_single (0 : Fin 2) fun q hq ↦
              Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hq]).trans ?_
            exact (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
              simp [P_XQY, PMF.pure_apply, hy]).trans (by simp [P_XQY])
          rw [hsum, ENNReal.toReal_one]
        rw [hmX0, one_mul]
        have hlt : hx₀_ne.choose.len < x₀.len :=
          (mem_strictShorterPrompts BoundedTokenSeq.len x₀ hx₀_ne.choose).mp hx₀_ne.choose_spec
        have hx₀_len : x₀.len = 4 := rfl
        rw [hx₀_len]
        exact (div_le_one (by norm_num : (0 : ℝ) < 4)).mpr
          (by exact_mod_cast (by omega : hx₀_ne.choose.len ≤ 4))
  have hobj_eq : ∀ z, IsStrictShorterLPFeasible BoundedTokenSeq.len
      (strictShorterRateVec BoundedTokenSeq.len P_XQY) 1 z →
      separableLPObj (strictShorterDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss) z = 1 := by
    intro z hz
    rw [separableLPObj_def]
    refine (Fintype.sum_eq_single x₀ fun x hx ↦ Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
    · have hd0 : strictShorterDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss x m = 0 :=
        Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp [P_XQY, PMF.pure_apply, hx]
      rw [hd0, zero_mul]
    · have hd_eq : ∀ m : strictShorterPrompts BoundedTokenSeq.len x₀,
          strictShorterDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss x₀ m = 1 := by
        intro m
        rw [strictShorterDistVec]
        refine (Fintype.sum_eq_single (0 : Fin 2) fun q hq ↦
          Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hq]).trans ?_
        refine (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
          simp [P_XQY, PMF.pure_apply, hy]).trans ?_
        have hlt : m.1.len < x₀.len :=
          (mem_strictShorterPrompts BoundedTokenSeq.len x₀ m.1).mp m.2
        have hne : m.1 ≠ x₀ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        simp [P_XQY, llm, hne, zeroOneLoss_pure]
      simp_rw [hd_eq, one_mul]; exact hz.2.1 x₀ hx₀_ne
  have hstrict1 : strictShorterPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 1 := by
    rw [strictShorterPrimalLP_def]
    exact csInf_eq_one_of_witness ⟨z₀, hz₀_feas, hobj_eq z₀ hz₀_feas⟩
      (fun v ⟨z, hz, hv⟩ ↦ hv ▸ (hobj_eq z hz).ge)
  exact ⟨hdr0, hstrict1, by rw [hdr0, hstrict1]; norm_num⟩

/-- Expected distortion vector indexed by prompt-query pair `(x, q)` and length-at-most
candidate `m`. -/
noncomputable def leLenAvgDistVec {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (xq : X × Q) (m : leLenPrompts len xq.1) : ℝ :=
  ∑ y : Y, (P_XQY (xq.1, xq.2, y)).toReal * d y (llm m.1 xq.2)

/-- Expected compression rate vector indexed by prompt-query pair `(x, q)` and length-at-most
candidate `m`. -/
noncomputable def leLenAvgRateVec {X Q Y : Type*} [Fintype X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (xq : X × Q)
    (m : leLenPrompts len xq.1) : ℝ :=
  (marginalXQ P_XQY xq).toReal * ((len m.1 : ℝ) / (len xq.1 : ℝ))

/-- Average query-aware primal LP over all length-at-most candidates `leLenPrompts len x`. -/
noncomputable def leLenAvgPrimalLP {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : ℝ :=
  separableLPVal (leLenAvgDistVec len P_XQY llm d) (leLenAvgRateVec len P_XQY) R

theorem leLenAvgPrimalLP_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    leLenAvgPrimalLP len P_XQY llm d R =
      separableLPVal (leLenAvgDistVec len P_XQY llm d) (leLenAvgRateVec len P_XQY) R :=
  rfl

/-- Conditional expected distortion vector for query `q` indexed by prompt `x` and
length-at-most candidate `m`. -/
noncomputable def leLenCondDistVec {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (m : leLenPrompts len x) : ℝ :=
  ∑ y : Y, ((condXYGivenQ P_XQY q hq) (x, y)).toReal * d y (llm m.1 q)

/-- Conditional expected compression rate vector for query `q` indexed by prompt `x` and
length-at-most candidate `m`. -/
noncomputable def leLenCondRateVec {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (m : leLenPrompts len x) : ℝ :=
  ((condXGivenQ P_XQY q hq) x).toReal * ((len m.1 : ℝ) / (len x : ℝ))

/-- Conditional query-aware primal LP for query `q` over all length-at-most candidates
`leLenPrompts len x`. -/
noncomputable def leLenCondPrimalLP {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) : ℝ :=
  separableLPVal (leLenCondDistVec len P_XQY llm d q hq) (leLenCondRateVec len P_XQY q hq) R

theorem leLenCondPrimalLP_def {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    leLenCondPrimalLP len P_XQY llm d q hq R =
      separableLPVal (leLenCondDistVec len P_XQY llm d q hq) (leLenCondRateVec len P_XQY q hq) R :=
  rfl

/-- Counterexample to the length-at-most candidate-set LP formulation (`{m | len m ≤ len x}`) on
`BoundedTokenSeq Bool 2` under zero-one loss: for `x₀ = [true, true]` and
`P_XQY = PMF.pure (x₀, 0, 0)`, allowing equal-length candidates `m₀ = [false, false] ≠ x₀` makes
both `leLenAvgPrimalLP` and `leLenCondPrimalLP` equal `0` at `R = 1`, whereas both
`avgQueryAwareDistortionRate` and `condQueryAwareDistortionRate` equal `1`. -/
theorem erratum_prop2_leLen_counterexample :
    let x₀ : BoundedTokenSeq Bool 2 := ⟨[true, true], Nat.zero_lt_succ 1, le_rfl⟩
    let m₀ : BoundedTokenSeq Bool 2 := ⟨[false, false], Nat.zero_lt_succ 1, le_rfl⟩
    let P_XQY : PMF (BoundedTokenSeq Bool 2 × Fin 2 × Fin 2) := PMF.pure (x₀, 0, 0)
    let hq₀ : 0 < marginalQ P_XQY 0 := by
      rw [marginalQ_apply]
      have h1 : (0 : ℝ≥0∞) < P_XQY (x₀, 0, 0) := by simp [P_XQY]
      have h2 : P_XQY (x₀, 0, 0) ≤ ∑ y : Fin 2, P_XQY (x₀, 0, y) := by
        rw [Fin.sum_univ_two]; exact le_self_add
      have h3 : (∑ y : Fin 2, P_XQY (x₀, 0, y)) ≤
          ∑ x : BoundedTokenSeq Bool 2, ∑ y : Fin 2, P_XQY (x, 0, y) :=
        Finset.single_le_sum (f := fun x : BoundedTokenSeq Bool 2 ↦
          ∑ y : Fin 2, P_XQY (x, 0, y)) (fun _ _ ↦ bot_le) (Finset.mem_univ x₀)
      exact h1.trans_le (h2.trans h3)
    let llm : BoundedTokenSeq Bool 2 → Fin 2 → PMF (Fin 2) :=
      fun m q ↦ if m = m₀ ∧ q = 0 then PMF.pure 0 else PMF.pure 1
    leLenAvgPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 0 ∧
      leLenCondPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 0 hq₀ 1 = 0 ∧
      avgQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 1 ∧
      condQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 0 hq₀ 1 = 1 := by
  classical
  intro x₀ m₀ P_XQY hq₀ llm
  have hm₀_mem : m₀ ∈ leLenPrompts BoundedTokenSeq.len x₀ := by rw [mem_leLenPrompts]; decide
  have hx₀_ne_m₀ : x₀ ≠ m₀ := by
    intro h; have hv := congrArg BoundedTokenSeq.val h; simp [x₀, m₀] at hv
  have hmQ0 : marginalQ P_XQY 0 = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_; rw [marginalQ_apply]
    have h2 : P_XQY (x₀, 0, 0) ≤ ∑ y : Fin 2, P_XQY (x₀, 0, y) := by
      rw [Fin.sum_univ_two]; exact le_self_add
    have h3 : (∑ y : Fin 2, P_XQY (x₀, 0, y)) ≤
        ∑ x : BoundedTokenSeq Bool 2, ∑ y : Fin 2, P_XQY (x, 0, y) :=
      Finset.single_le_sum (f := fun x : BoundedTokenSeq Bool 2 ↦
        ∑ y : Fin 2, P_XQY (x, 0, y)) (fun _ _ ↦ bot_le) (Finset.mem_univ x₀)
    simpa [P_XQY] using h2.trans h3
  have hmQ0_real : (marginalQ P_XQY 0).toReal = 1 := by rw [hmQ0, ENNReal.toReal_one]
  have hmQ1 : marginalQ P_XQY 1 = 0 := by
    rw [marginalQ_apply]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply]
  have hmXQ_eq : ∀ xq : BoundedTokenSeq Bool 2 × Fin 2,
      (marginalXQ P_XQY xq).toReal = if xq = (x₀, 0) then 1 else 0 := by
    intro xq
    rw [marginalXQ_apply, ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _]
    split_ifs with h
    · rw [h]; exact (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
        simp [P_XQY, PMF.pure_apply, hy]).trans (by simp [P_XQY])
    · exact Finset.sum_eq_zero fun y _ ↦ by
        have hne : (xq.1, xq.2, y) ≠ (x₀, 0, 0) := fun h1 ↦ h (by cases xq; simp_all)
        simp [P_XQY, PMF.pure_apply, hne]
  let z_avg : ∀ xq : BoundedTokenSeq Bool 2 × Fin 2, leLenPrompts BoundedTokenSeq.len xq.1 → ℝ :=
    fun xq m ↦ if xq = (x₀, 0) then if m.1 = m₀ then 1 else 0
      else if m.1 = xq.1 then 1 else 0
  have hz_avg_feas : IsSeparableLPFeasible (leLenAvgRateVec BoundedTokenSeq.len P_XQY) 1 z_avg := by
    rw [isSeparableLPFeasible_iff]
    refine ⟨fun xq m ↦ ?_, fun xq ↦ ?_, ?_⟩
    · dsimp only [z_avg]; split_ifs <;> norm_num
    · dsimp only [z_avg]; split_ifs with h
      · exact sum_subtype_indicator_eq_one m₀ ((congrArg Prod.fst h) ▸ hm₀_mem)
      · exact sum_subtype_indicator_eq_one xq.1
          ((mem_leLenPrompts BoundedTokenSeq.len xq.1 xq.1).mpr le_rfl)
    · refine (Fintype.sum_eq_single (x₀, (0 : Fin 2)) fun xq hxq ↦
        Finset.sum_eq_zero fun m _ ↦ by simp [leLenAvgRateVec, hmXQ_eq, hxq]).trans_le ?_
      simp only [z_avg, ↓reduceIte]
      refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
        simp [Subtype.val_injective.ne hm]).trans_le ?_
      simp only [↓reduceIte, mul_one, leLenAvgRateVec, hmXQ_eq, one_mul]
      norm_num [m₀, x₀, BoundedTokenSeq.len_def]
  have hz_avg_obj : separableLPObj (leLenAvgDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss)
      z_avg = 0 := by
    rw [separableLPObj_def]
    refine (Fintype.sum_eq_single (x₀, (0 : Fin 2)) fun xq hxq ↦
      Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
    · have hd0 : leLenAvgDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss xq m = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hne : (xq.1, xq.2, y) ≠ (x₀, 0, 0) := fun h ↦ hxq (by cases xq; simp_all)
          simp [P_XQY, PMF.pure_apply, hne]
      rw [hd0, zero_mul]
    · simp only [z_avg, ↓reduceIte]
      refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
        simp [Subtype.val_injective.ne hm]).trans ?_
      simp only [↓reduceIte, mul_one, leLenAvgDistVec]
      refine (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
        simp [P_XQY, PMF.pure_apply, hy]).trans ?_
      simp only [P_XQY, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, llm, and_self]
      rw [zeroOneLoss_pure]; simp
  have havg_leLen : leLenAvgPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 0 :=
    separableLPVal_eq_zero_of_witness _ _ 1
      (fun xq m ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))
      z_avg hz_avg_feas hz_avg_obj
  let z_cond : ∀ x : BoundedTokenSeq Bool 2, leLenPrompts BoundedTokenSeq.len x → ℝ :=
    fun x m ↦ if x = x₀ then if m.1 = m₀ then 1 else 0 else if m.1 = x then 1 else 0
  have hz_cond_feas : IsSeparableLPFeasible (leLenCondRateVec BoundedTokenSeq.len P_XQY 0 hq₀)
      1 z_cond := by
    rw [isSeparableLPFeasible_iff]
    refine ⟨fun x m ↦ ?_, fun x ↦ ?_, ?_⟩
    · dsimp only [z_cond]; split_ifs <;> norm_num
    · dsimp only [z_cond]; split_ifs with h
      · subst h; exact sum_subtype_indicator_eq_one m₀ hm₀_mem
      · exact sum_subtype_indicator_eq_one x ((mem_leLenPrompts BoundedTokenSeq.len x x).mpr le_rfl)
    · refine (Fintype.sum_eq_single x₀ fun x hx ↦ Finset.sum_eq_zero fun m _ ↦ ?_).trans_le ?_
      · rw [leLenCondRateVec, toReal_condXGivenQ_apply, hmXQ_eq]
        simp [hx]
      · simp only [z_cond, ↓reduceIte]
        refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
          simp [Subtype.val_injective.ne hm]).trans_le ?_
        simp only [↓reduceIte, mul_one, leLenCondRateVec, toReal_condXGivenQ_apply, hmQ0_real,
          div_one, hmXQ_eq, one_mul]
        norm_num [m₀, x₀, BoundedTokenSeq.len_def]
  have hz_cond_obj :
      separableLPObj (leLenCondDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss 0 hq₀)
        z_cond = 0 := by
    rw [separableLPObj_def]
    refine (Fintype.sum_eq_single x₀ fun x hx ↦ Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
    · have hd0 : leLenCondDistVec BoundedTokenSeq.len P_XQY llm zeroOneLoss 0 hq₀ x m = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hx]
      rw [hd0, zero_mul]
    · simp only [z_cond, ↓reduceIte]
      refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
        simp [Subtype.val_injective.ne hm]).trans ?_
      simp only [↓reduceIte, mul_one, leLenCondDistVec]
      refine (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
        simp [P_XQY, PMF.pure_apply, hy]).trans ?_
      simp only [toReal_condXYGivenQ_apply, P_XQY, PMF.pure_apply, ↓reduceIte, hmQ0_real,
        div_one, ENNReal.toReal_one, one_mul, llm, and_self]
      rw [zeroOneLoss_pure]; simp
  have hcond_leLen : leLenCondPrimalLP BoundedTokenSeq.len P_XQY llm zeroOneLoss 0 hq₀ 1 = 0 :=
    separableLPVal_eq_zero_of_witness _ _ 1
      (fun x m ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))
      z_cond hz_cond_feas hz_cond_obj
  have hqcomp_dist : ∀ qcomp : BoundedTokenSeq Bool 2 → Fin 2 → PMF (BoundedTokenSeq Bool 2),
      IsQueryAwareCompressor BoundedTokenSeq.len qcomp →
      avgQueryAwareDistortion P_XQY llm zeroOneLoss qcomp = 1 := by
    intro qcomp hqcomp
    have hm0_zero : qcomp x₀ 0 m₀ = 0 :=
      ((isQueryAwareCompressor_def BoundedTokenSeq.len qcomp).mp hqcomp x₀ 0 m₀).2
        rfl hx₀_ne_m₀.symm
    rw [avgQueryAwareDistortion_eq_sum]
    refine (Fintype.sum_eq_single x₀ fun x hx ↦
      Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hx])).trans ?_
    refine (Fintype.sum_eq_single (0 : Fin 2) fun q hq ↦
      Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hq])).trans ?_
    have hterm : ∀ m : BoundedTokenSeq Bool 2,
        (qcomp x₀ 0 m).toReal * ∑ y : Fin 2,
          (P_XQY (x₀, 0, y)).toReal * zeroOneLoss y (llm m 0) =
        (qcomp x₀ 0 m).toReal := by
      intro m
      by_cases hm : m = m₀
      · subst hm; simp [hm0_zero]
      · refine (congrArg ((qcomp x₀ 0 m).toReal * ·)
          ((Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
            simp [P_XQY, PMF.pure_apply, hy]).trans ?_)).trans (mul_one _)
        simp only [P_XQY, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
          llm, hm, false_and, ↓reduceIte]
        rw [zeroOneLoss_pure]; simp
    simp_rw [hterm]
    exact PMF.sum_toReal_eq_one (qcomp x₀ 0)
  have hq1_not : ¬ (0 < marginalQ P_XQY 1) := by rw [hmQ1]; exact lt_irrefl 0
  have hqcomp_cond_dist : ∀ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp →
      condQueryAwareDistortion P_XQY llm zeroOneLoss 0 hq₀ qcomp = 1 := by
    intro qcomp hqcomp
    have havg := hqcomp_dist qcomp hqcomp
    rw [avgQueryAwareDistortion_eq_sum_condQueryAwareDistortion, Fin.sum_univ_two,
      dite_eq_left_of_eq_true (eq_true hq₀), hmQ0_real, one_mul,
      dite_eq_right_of_eq_false (eq_false hq1_not), add_zero] at havg
    exact havg
  let qid := liftAgnosticCompressor (Fin 2) (identityCompressor (BoundedTokenSeq Bool 2))
  have hqid_comp : IsQueryAwareCompressor BoundedTokenSeq.len qid :=
    isQueryAwareCompressor_liftAgnosticCompressor (isCompressor_identityCompressor _)
  have hqid_avg_rate : avgQueryAwareRate BoundedTokenSeq.len P_XQY qid ≤ 1 := by
    rw [avgQueryAwareRate_liftAgnosticCompressor]
    exact (compressorRate_identityCompressor _ _ BoundedTokenSeq.len_pos).le
  have hqid_cond_rate : condQueryAwareRate BoundedTokenSeq.len P_XQY 0 hq₀ qid ≤ 1 := by
    have havg := hqid_avg_rate
    rw [avgQueryAwareRate_eq_sum_condQueryAwareRate, Fin.sum_univ_two,
      dite_eq_left_of_eq_true (eq_true hq₀), hmQ0_real, one_mul,
      dite_eq_right_of_eq_false (eq_false hq1_not), add_zero] at havg
    exact havg
  have havg_op : avgQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 1 = 1 := by
    rw [avgQueryAwareDistortionRate_def]
    exact csInf_eq_one_of_witness ⟨qid, hqid_comp, hqid_avg_rate, hqcomp_dist qid hqid_comp⟩
      (fun D ⟨qcomp, hqc, _, hD⟩ ↦ hD ▸ (hqcomp_dist qcomp hqc).ge)
  have hcond_op :
      condQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm zeroOneLoss 0 hq₀ 1 = 1 := by
    rw [condQueryAwareDistortionRate_def]
    exact csInf_eq_one_of_witness
      ⟨qid, hqid_comp, hqid_cond_rate, hqcomp_cond_dist qid hqid_comp⟩
      (fun D ⟨qcomp, hqc, _, hD⟩ ↦ hD ▸ (hqcomp_cond_dist qcomp hqc).ge)
  exact ⟨havg_leLen, hcond_leLen, havg_op, hcond_op⟩

/-- Two-point full-support distribution on `Fin 2` placing mass `4 / 5` on `0` when `b` holds and
mass `1 / 5` on `0` otherwise. -/
noncomputable def errataTwoPointPMF (b : Bool) : PMF (Fin 2) :=
  PMF.ofFintype
    (fun y : Fin 2 ↦ if (y == 0) == b then (4 / 5 : ℝ≥0∞) else (1 / 5 : ℝ≥0∞))
    (by
      rw [Fin.sum_univ_two]
      cases b
      · change (1 : ℝ≥0∞) / 5 + 4 / 5 = 1
        have h14 : (1 : ℝ≥0∞) + 4 = 5 := by norm_num
        rw [← ENNReal.add_div, h14]
        exact ENNReal.div_self (by norm_num) (by norm_num)
      · change (4 : ℝ≥0∞) / 5 + 1 / 5 = 1
        have h41 : (4 : ℝ≥0∞) + 1 = 5 := by norm_num
        rw [← ENNReal.add_div, h41]
        exact ENNReal.div_self (by norm_num) (by norm_num))

private lemma errataTwoPointPMF_pos (b : Bool) (y : Fin 2) :
    0 < errataTwoPointPMF b y := by
  dsimp only [errataTwoPointPMF]
  rw [PMF.ofFintype_apply]
  cases b <;> rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> norm_num

private lemma logLoss_zero_errataTwoPointPMF_true :
    logLoss 0 (errataTwoPointPMF true) = -Real.log (4 / 5) := by
  have h : (errataTwoPointPMF true 0).toReal = 4 / 5 := by simp [errataTwoPointPMF]
  rw [logLoss_def, h]

private lemma logLoss_zero_errataTwoPointPMF_false :
    logLoss 0 (errataTwoPointPMF false) = -Real.log (1 / 5) := by
  have h : (errataTwoPointPMF false 0).toReal = 1 / 5 := by simp [errataTwoPointPMF]
  rw [logLoss_def, h]

private lemma neg_log_four_fifths_lt_neg_log_one_fifth :
    -Real.log (4 / 5 : ℝ) < -Real.log (1 / 5 : ℝ) :=
  neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))

private lemma logLoss_zero_errataTwoPointPMF_ge (b : Bool) :
    -Real.log (4 / 5) ≤ logLoss 0 (errataTwoPointPMF b) := by
  cases b
  · rw [logLoss_zero_errataTwoPointPMF_false]
    exact neg_log_four_fifths_lt_neg_log_one_fifth.le
  · rw [logLoss_zero_errataTwoPointPMF_true]

/-- Counterexample to the literal Proposition 2 length-at-most candidate-set LP formulation
(`{m | len m ≤ len x}`) under logarithmic loss `logLoss` (`\distlog`) on a full-support LLM over
`BoundedTokenSeq Bool 2`: for `x₀ = [true, true]`, `m₀ = [false, false] ≠ x₀`, and
`P_XQY = PMF.pure (x₀, 0, 0)`, every LLM output mass is strictly positive (`∀ m q y, 0 < llm m q y`
so `logLossEReal y (llm m q) = (logLoss y (llm m q) : EReal)` everywhere), yet both
`leLenAvgPrimalLP` and `leLenCondPrimalLP` equal `-Real.log (4 / 5)` at `R = 1` whereas both
`avgQueryAwareDistortionRate` and `condQueryAwareDistortionRate` equal `-Real.log (1 / 5)`,
strictly larger than the literal length-at-most LP values. -/
theorem erratum_prop2_leLen_logLoss_counterexample :
    let x₀ : BoundedTokenSeq Bool 2 := ⟨[true, true], Nat.zero_lt_succ 1, le_rfl⟩
    let m₀ : BoundedTokenSeq Bool 2 := ⟨[false, false], Nat.zero_lt_succ 1, le_rfl⟩
    let P_XQY : PMF (BoundedTokenSeq Bool 2 × Fin 2 × Fin 2) := PMF.pure (x₀, 0, 0)
    let hq₀ : 0 < marginalQ P_XQY 0 := by
      rw [marginalQ_apply]
      have h1 : (0 : ℝ≥0∞) < P_XQY (x₀, 0, 0) := by simp [P_XQY]
      have h2 : P_XQY (x₀, 0, 0) ≤ ∑ y : Fin 2, P_XQY (x₀, 0, y) := by
        rw [Fin.sum_univ_two]; exact le_self_add
      have h3 : (∑ y : Fin 2, P_XQY (x₀, 0, y)) ≤
          ∑ x : BoundedTokenSeq Bool 2, ∑ y : Fin 2, P_XQY (x, 0, y) :=
        Finset.single_le_sum (f := fun x : BoundedTokenSeq Bool 2 ↦
          ∑ y : Fin 2, P_XQY (x, 0, y)) (fun _ _ ↦ bot_le) (Finset.mem_univ x₀)
      exact h1.trans_le (h2.trans h3)
    let llm : BoundedTokenSeq Bool 2 → Fin 2 → PMF (Fin 2) :=
      fun m q ↦ errataTwoPointPMF (decide (m = m₀ ∧ q = 0))
    (∀ m q y, 0 < llm m q y) ∧
      (∀ m q y, logLossEReal y (llm m q) = (logLoss y (llm m q) : EReal)) ∧
      leLenAvgPrimalLP BoundedTokenSeq.len P_XQY llm logLoss 1 = -Real.log (4 / 5) ∧
      leLenCondPrimalLP BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ 1 = -Real.log (4 / 5) ∧
      avgQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm logLoss 1 = -Real.log (1 / 5) ∧
      condQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ 1 =
        -Real.log (1 / 5) ∧
      leLenAvgPrimalLP BoundedTokenSeq.len P_XQY llm logLoss 1 <
        avgQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm logLoss 1 ∧
      leLenCondPrimalLP BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ 1 <
        condQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ 1 := by
  classical
  intro x₀ m₀ P_XQY hq₀ llm
  have hllm_pos : ∀ m q y, 0 < llm m q y := fun m q y ↦ errataTwoPointPMF_pos _ y
  have hllm_ereal : ∀ m q y, logLossEReal y (llm m q) = (logLoss y (llm m q) : EReal) :=
    fun m q y ↦ logLossEReal_eq_coe_logLoss (hllm_pos m q y)
  have hm₀_mem : m₀ ∈ leLenPrompts BoundedTokenSeq.len x₀ := by rw [mem_leLenPrompts]; decide
  have hx₀_ne_m₀ : x₀ ≠ m₀ := by
    intro h; have hv := congrArg BoundedTokenSeq.val h; simp [x₀, m₀] at hv
  have hmQ0 : marginalQ P_XQY 0 = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_; rw [marginalQ_apply]
    have h2 : P_XQY (x₀, 0, 0) ≤ ∑ y : Fin 2, P_XQY (x₀, 0, y) := by
      rw [Fin.sum_univ_two]; exact le_self_add
    have h3 : (∑ y : Fin 2, P_XQY (x₀, 0, y)) ≤
        ∑ x : BoundedTokenSeq Bool 2, ∑ y : Fin 2, P_XQY (x, 0, y) :=
      Finset.single_le_sum (f := fun x : BoundedTokenSeq Bool 2 ↦
        ∑ y : Fin 2, P_XQY (x, 0, y)) (fun _ _ ↦ bot_le) (Finset.mem_univ x₀)
    simpa [P_XQY] using h2.trans h3
  have hmQ0_real : (marginalQ P_XQY 0).toReal = 1 := by rw [hmQ0, ENNReal.toReal_one]
  have hmQ1 : marginalQ P_XQY 1 = 0 := by
    rw [marginalQ_apply]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply]
  have hmXQ_eq : ∀ xq : BoundedTokenSeq Bool 2 × Fin 2,
      (marginalXQ P_XQY xq).toReal = if xq = (x₀, 0) then 1 else 0 := by
    intro xq
    rw [marginalXQ_apply, ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _]
    split_ifs with h
    · rw [h]; exact (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
        simp [P_XQY, PMF.pure_apply, hy]).trans (by simp [P_XQY])
    · exact Finset.sum_eq_zero fun y _ ↦ by
        have hne : (xq.1, xq.2, y) ≠ (x₀, 0, 0) := fun h1 ↦ h (by cases xq; simp_all)
        simp [P_XQY, PMF.pure_apply, hne]
  let z_avg : ∀ xq : BoundedTokenSeq Bool 2 × Fin 2, leLenPrompts BoundedTokenSeq.len xq.1 → ℝ :=
    fun xq m ↦ if xq = (x₀, 0) then if m.1 = m₀ then 1 else 0
      else if m.1 = xq.1 then 1 else 0
  have hz_avg_feas : IsSeparableLPFeasible (leLenAvgRateVec BoundedTokenSeq.len P_XQY) 1 z_avg := by
    rw [isSeparableLPFeasible_iff]
    refine ⟨fun xq m ↦ ?_, fun xq ↦ ?_, ?_⟩
    · dsimp only [z_avg]; split_ifs <;> norm_num
    · dsimp only [z_avg]; split_ifs with h
      · exact sum_subtype_indicator_eq_one m₀ ((congrArg Prod.fst h) ▸ hm₀_mem)
      · exact sum_subtype_indicator_eq_one xq.1
          ((mem_leLenPrompts BoundedTokenSeq.len xq.1 xq.1).mpr le_rfl)
    · refine (Fintype.sum_eq_single (x₀, (0 : Fin 2)) fun xq hxq ↦
        Finset.sum_eq_zero fun m _ ↦ by simp [leLenAvgRateVec, hmXQ_eq, hxq]).trans_le ?_
      simp only [z_avg, ↓reduceIte]
      refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
        simp [Subtype.val_injective.ne hm]).trans_le ?_
      simp only [↓reduceIte, mul_one, leLenAvgRateVec, hmXQ_eq, one_mul]
      norm_num [m₀, x₀, BoundedTokenSeq.len_def]
  have hd_avg_x0 : ∀ m : leLenPrompts BoundedTokenSeq.len x₀,
      leLenAvgDistVec BoundedTokenSeq.len P_XQY llm logLoss (x₀, 0) m =
        logLoss 0 (llm m.1 0) := by
    intro m
    rw [leLenAvgDistVec]
    refine (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
      simp [P_XQY, PMF.pure_apply, hy]).trans ?_
    simp [P_XQY]
  have hz_avg_obj : separableLPObj (leLenAvgDistVec BoundedTokenSeq.len P_XQY llm logLoss)
      z_avg = -Real.log (4 / 5) := by
    rw [separableLPObj_def]
    refine (Fintype.sum_eq_single (x₀, (0 : Fin 2)) fun xq hxq ↦
      Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
    · have hd0 : leLenAvgDistVec BoundedTokenSeq.len P_XQY llm logLoss xq m = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hne : (xq.1, xq.2, y) ≠ (x₀, 0, 0) := fun h ↦ hxq (by cases xq; simp_all)
          simp [P_XQY, PMF.pure_apply, hne]
      rw [hd0, zero_mul]
    · simp only [z_avg, ↓reduceIte]
      refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
        simp [Subtype.val_injective.ne hm]).trans ?_
      simp only [↓reduceIte, mul_one, hd_avg_x0, llm, and_self, decide_true,
        logLoss_zero_errataTwoPointPMF_true]
  have havg_leLen :
      leLenAvgPrimalLP BoundedTokenSeq.len P_XQY llm logLoss 1 = -Real.log (4 / 5) := by
    rw [leLenAvgPrimalLP_def, separableLPVal_def]
    refine csInf_eq_const_of_witness ⟨z_avg, hz_avg_feas, hz_avg_obj⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [separableLPObj_def]
    have hsingle :
        ∑ xq, ∑ m, leLenAvgDistVec BoundedTokenSeq.len P_XQY llm logLoss xq m * z xq m =
          ∑ m, logLoss 0 (llm m.1 0) * z (x₀, 0) m := by
      refine (Fintype.sum_eq_single (x₀, (0 : Fin 2)) fun xq hxq ↦
        Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
      · have hd0 : leLenAvgDistVec BoundedTokenSeq.len P_XQY llm logLoss xq m = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by
            have hne : (xq.1, xq.2, y) ≠ (x₀, 0, 0) := fun h ↦ hxq (by cases xq; simp_all)
            simp [P_XQY, PMF.pure_apply, hne]
        rw [hd0, zero_mul]
      · simp_rw [hd_avg_x0]
    rw [hsingle]
    calc
      -Real.log (4 / 5) = -Real.log (4 / 5) * ∑ m, z (x₀, 0) m := by
            rw [hz.sum_eq_one (x₀, 0), mul_one]
      _ = ∑ m, (-Real.log (4 / 5)) * z (x₀, 0) m := Finset.mul_sum _ _ _
      _ ≤ ∑ m, logLoss 0 (llm m.1 0) * z (x₀, 0) m :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_right (logLoss_zero_errataTwoPointPMF_ge _)
                (hz.nonneg (x₀, 0) m)
  let z_cond : ∀ x : BoundedTokenSeq Bool 2, leLenPrompts BoundedTokenSeq.len x → ℝ :=
    fun x m ↦ if x = x₀ then if m.1 = m₀ then 1 else 0 else if m.1 = x then 1 else 0
  have hz_cond_feas : IsSeparableLPFeasible (leLenCondRateVec BoundedTokenSeq.len P_XQY 0 hq₀)
      1 z_cond := by
    rw [isSeparableLPFeasible_iff]
    refine ⟨fun x m ↦ ?_, fun x ↦ ?_, ?_⟩
    · dsimp only [z_cond]; split_ifs <;> norm_num
    · dsimp only [z_cond]; split_ifs with h
      · subst h; exact sum_subtype_indicator_eq_one m₀ hm₀_mem
      · exact sum_subtype_indicator_eq_one x ((mem_leLenPrompts BoundedTokenSeq.len x x).mpr le_rfl)
    · refine (Fintype.sum_eq_single x₀ fun x hx ↦ Finset.sum_eq_zero fun m _ ↦ ?_).trans_le ?_
      · rw [leLenCondRateVec, toReal_condXGivenQ_apply, hmXQ_eq]
        simp [hx]
      · simp only [z_cond, ↓reduceIte]
        refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
          simp [Subtype.val_injective.ne hm]).trans_le ?_
        simp only [↓reduceIte, mul_one, leLenCondRateVec, toReal_condXGivenQ_apply, hmQ0_real,
          div_one, hmXQ_eq, one_mul]
        norm_num [m₀, x₀, BoundedTokenSeq.len_def]
  have hd_cond_x0 : ∀ m : leLenPrompts BoundedTokenSeq.len x₀,
      leLenCondDistVec BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ x₀ m =
        logLoss 0 (llm m.1 0) := by
    intro m
    rw [leLenCondDistVec]
    refine (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
      simp [P_XQY, PMF.pure_apply, hy]).trans ?_
    simp only [toReal_condXYGivenQ_apply, P_XQY, PMF.pure_apply, ↓reduceIte, hmQ0_real, div_one,
      ENNReal.toReal_one, one_mul]
  have hz_cond_obj :
      separableLPObj (leLenCondDistVec BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀)
        z_cond = -Real.log (4 / 5) := by
    rw [separableLPObj_def]
    refine (Fintype.sum_eq_single x₀ fun x hx ↦ Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
    · have hd0 : leLenCondDistVec BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ x m = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hx]
      rw [hd0, zero_mul]
    · simp only [z_cond, ↓reduceIte]
      refine (Fintype.sum_eq_single ⟨m₀, hm₀_mem⟩ fun m hm ↦ by
        simp [Subtype.val_injective.ne hm]).trans ?_
      simp only [↓reduceIte, mul_one, hd_cond_x0, llm, and_self, decide_true,
        logLoss_zero_errataTwoPointPMF_true]
  have hcond_leLen :
      leLenCondPrimalLP BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ 1 = -Real.log (4 / 5) := by
    rw [leLenCondPrimalLP_def, separableLPVal_def]
    refine csInf_eq_const_of_witness ⟨z_cond, hz_cond_feas, hz_cond_obj⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [separableLPObj_def]
    have hsingle :
        ∑ x, ∑ m, leLenCondDistVec BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ x m * z x m =
          ∑ m, logLoss 0 (llm m.1 0) * z x₀ m := by
      refine (Fintype.sum_eq_single x₀ fun x hx ↦
        Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
      · have hd0 : leLenCondDistVec BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ x m = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hx]
        rw [hd0, zero_mul]
      · simp_rw [hd_cond_x0]
    rw [hsingle]
    calc
      -Real.log (4 / 5) = -Real.log (4 / 5) * ∑ m, z x₀ m := by
            rw [hz.sum_eq_one x₀, mul_one]
      _ = ∑ m, (-Real.log (4 / 5)) * z x₀ m := Finset.mul_sum _ _ _
      _ ≤ ∑ m, logLoss 0 (llm m.1 0) * z x₀ m :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_right (logLoss_zero_errataTwoPointPMF_ge _)
                (hz.nonneg x₀ m)
  have hqcomp_dist : ∀ qcomp : BoundedTokenSeq Bool 2 → Fin 2 → PMF (BoundedTokenSeq Bool 2),
      IsQueryAwareCompressor BoundedTokenSeq.len qcomp →
      avgQueryAwareDistortion P_XQY llm logLoss qcomp = -Real.log (1 / 5) := by
    intro qcomp hqcomp
    have hm0_zero : qcomp x₀ 0 m₀ = 0 :=
      ((isQueryAwareCompressor_def BoundedTokenSeq.len qcomp).mp hqcomp x₀ 0 m₀).2
        rfl hx₀_ne_m₀.symm
    rw [avgQueryAwareDistortion_eq_sum]
    refine (Fintype.sum_eq_single x₀ fun x hx ↦
      Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hx])).trans ?_
    refine (Fintype.sum_eq_single (0 : Fin 2) fun q hq ↦
      Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun y _ ↦ by simp [P_XQY, PMF.pure_apply, hq])).trans ?_
    have hterm : ∀ m : BoundedTokenSeq Bool 2,
        (qcomp x₀ 0 m).toReal * ∑ y : Fin 2,
          (P_XQY (x₀, 0, y)).toReal * logLoss y (llm m 0) =
        (qcomp x₀ 0 m).toReal * (-Real.log (1 / 5)) := by
      intro m
      by_cases hm : m = m₀
      · subst hm; simp [hm0_zero]
      · congr 1
        refine (Fintype.sum_eq_single (0 : Fin 2) fun y hy ↦ by
          simp [P_XQY, PMF.pure_apply, hy]).trans ?_
        simp only [P_XQY, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
          llm, hm, false_and, decide_false, logLoss_zero_errataTwoPointPMF_false]
    simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hq1_not : ¬ (0 < marginalQ P_XQY 1) := by rw [hmQ1]; exact lt_irrefl 0
  have hqcomp_cond_dist : ∀ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp →
      condQueryAwareDistortion P_XQY llm logLoss 0 hq₀ qcomp = -Real.log (1 / 5) := by
    intro qcomp hqcomp
    have havg := hqcomp_dist qcomp hqcomp
    rw [avgQueryAwareDistortion_eq_sum_condQueryAwareDistortion, Fin.sum_univ_two,
      dite_eq_left_of_eq_true (eq_true hq₀), hmQ0_real, one_mul,
      dite_eq_right_of_eq_false (eq_false hq1_not), add_zero] at havg
    exact havg
  let qid := liftAgnosticCompressor (Fin 2) (identityCompressor (BoundedTokenSeq Bool 2))
  have hqid_comp : IsQueryAwareCompressor BoundedTokenSeq.len qid :=
    isQueryAwareCompressor_liftAgnosticCompressor (isCompressor_identityCompressor _)
  have hqid_avg_rate : avgQueryAwareRate BoundedTokenSeq.len P_XQY qid ≤ 1 := by
    rw [avgQueryAwareRate_liftAgnosticCompressor]
    exact (compressorRate_identityCompressor _ _ BoundedTokenSeq.len_pos).le
  have hqid_cond_rate : condQueryAwareRate BoundedTokenSeq.len P_XQY 0 hq₀ qid ≤ 1 := by
    have havg := hqid_avg_rate
    rw [avgQueryAwareRate_eq_sum_condQueryAwareRate, Fin.sum_univ_two,
      dite_eq_left_of_eq_true (eq_true hq₀), hmQ0_real, one_mul,
      dite_eq_right_of_eq_false (eq_false hq1_not), add_zero] at havg
    exact havg
  have havg_op :
      avgQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm logLoss 1 =
        -Real.log (1 / 5) := by
    rw [avgQueryAwareDistortionRate_def]
    exact csInf_eq_const_of_witness ⟨qid, hqid_comp, hqid_avg_rate, hqcomp_dist qid hqid_comp⟩
      (fun D ⟨qcomp, hqc, _, hD⟩ ↦ hD ▸ (hqcomp_dist qcomp hqc).ge)
  have hcond_op :
      condQueryAwareDistortionRate BoundedTokenSeq.len P_XQY llm logLoss 0 hq₀ 1 =
        -Real.log (1 / 5) := by
    rw [condQueryAwareDistortionRate_def]
    exact csInf_eq_const_of_witness
      ⟨qid, hqid_comp, hqid_cond_rate, hqcomp_cond_dist qid hqid_comp⟩
      (fun D ⟨qcomp, hqc, _, hD⟩ ↦ hD ▸ (hqcomp_cond_dist qcomp hqc).ge)
  have hlt := neg_log_four_fifths_lt_neg_log_one_fifth
  exact ⟨hllm_pos, hllm_ereal, havg_leLen, hcond_leLen, havg_op, hcond_op,
    by rw [havg_leLen, havg_op]; exact hlt, by rw [hcond_leLen, hcond_op]; exact hlt⟩

end PrimalLPErrata

end Papers.arxiv_2407_15504
