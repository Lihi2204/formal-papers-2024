module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ChenRational
public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Chen Partial Derivations, Weight Grading, and Difference Operators

This module formalizes the negative partial derivations $\partial_i = -\partial/\partial x_i$,
their action and invariance on the Chen fraction space $\mathbb{Q} F^{\mathrm{Ch}}$, the
homogeneous weight grading $\mathbb{Q} F^{\mathrm{Ch}} = \bigoplus_{m \ge 0} \mathbb{Q} F_m$,
and the difference derivations $d_{i, j} = \partial_i - \partial_j$ together with the differential
generation formula for arbitrary Chen fractions from unit-exponent Chen fractions in Sections 3.1
and 3.3 of Li Guo, Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle
algebra and fractions from multiple zeta values* (`arXiv:2401.01372`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01372.ratFuncNegPDeriv`,
  `Papers.arxiv_2401_01372.ratFuncNegPDeriv_comm`:
  commuting negative partial derivations $\partial_i = -\partial/\partial x_i$ on `ChenRatFunc`.
- `Papers.arxiv_2401_01372.ChenIdx.incExp`, `Papers.arxiv_2401_01372.ChenIdx.incExpAt`:
  single-entry exponent increment operations on `ChenIdx` preserving variables and depth and
  increasing weight by one.
- `Papers.arxiv_2401_01372.ratFuncNegPDeriv_chenEval_of_notMem`,
  `Papers.arxiv_2401_01372.ratFuncNegPDeriv_chenEval_of_eq`,
  `Papers.arxiv_2401_01372.ratFuncNegPDeriv_mem_chenFractionSpace`:
  explicit partial derivative formula on Chen fractions and closure of `ChenFractionSpace`.
- `Papers.arxiv_2401_01372.chenPartial`,
  `Papers.arxiv_2401_01372.chenBasis_repr_chenPartial_varFinset_subset`,
  `Papers.arxiv_2401_01372.coe_chenPartial_mul`:
  restricted partial derivations on `ChenFractionSpace` (with $\partial_0 = 0$), variable-support
  invariance, and Leibniz rule.
- `Papers.arxiv_2401_01372.chenWeightSubmodule`,
  `Papers.arxiv_2401_01372.directSum_isInternal_chenWeightSubmodule`,
  `Papers.arxiv_2401_01372.chenPartial_mem_chenWeightSubmodule`:
  internal direct-sum weight grading of `ChenFractionSpace` and degree-$1$ shift of `chenPartial`.
- `Papers.arxiv_2401_01372.chenDiffDeriv`,
  `Papers.arxiv_2401_01372.chenDiffDeriv_chenFrac_step`,
  `Papers.arxiv_2401_01372.chenPartial_eq_sum_chenDiffDeriv`,
  `Papers.arxiv_2401_01372.ChenIdx.unitOfVars`,
  `Papers.arxiv_2401_01372.chenFrac_eq_prod_chenDiffDeriv_replicate_one`:
  difference derivations $d_{i, j} = \partial_i - \partial_j$, single-exponent raising step,
  telescoping decomposition, and differential generation of Chen fractions from unit-exponent
  fractions.

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 3.1:
  - Negative partial derivations $\partial_i = -\partial/\partial x_i$ (`L870–875`):
    `ratFuncNegPDeriv`, `ratFuncNegPDeriv_comm`,
    `ratFuncNegPDeriv_mem_chenFractionSpace`, `chenPartial`, `chenPartial_comm`,
    `coe_chenPartial_mul`.
  - Weight grading and degree-$1$ derivation shift (`L877–884`, `L1116–1125`):
    `chenWeightSubmodule`, `directSum_isInternal_chenWeightSubmodule`,
    `chenPartial_mem_chenWeightSubmodule`.
- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 3.3 (`L962–971`, `L1014–1020`) and Subsection 4.2
  (`L1358–1370`):
  - Explicit action of $\partial_{\ell_i}$ on Chen fractions (`L1360`):
    `ratFuncNegPDeriv_chenEval_of_notMem`, `ratFuncNegPDeriv_chenEval_of_eq`,
    `chenPartial_chenFrac_of_notMem`, `chenPartial_chenFrac_of_eq`.
  - Difference derivations $d_{i, j} = \partial_i - \partial_j$ and differential generation
    identity: `chenDiffDeriv`,
    `chenDiffDeriv_comm`, `chenDiffDeriv_chenFrac_step`, `chenPartial_eq_sum_chenDiffDeriv`,
    `ChenIdx.unitOfVars`, `chenFrac_eq_prod_chenDiffDeriv_replicate_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01372

/-! ### Part 1: Negative Partial Derivations on `ChenRatFunc` -/

/-- The negative partial derivation $\partial_i = -\partial/\partial x_i$ on the multivariate
rational function field `ChenRatFunc`, obtained by localizing `MvPolynomial.pderiv i` at all
nonzero polynomials and negating. -/
noncomputable def ratFuncNegPDeriv (i : ℕ+) : Derivation ℚ ChenRatFunc ChenRatFunc :=
  -((MvPolynomial.pderiv i :
      Derivation ℚ (MvPolynomial ℕ+ ℚ) (MvPolynomial ℕ+ ℚ)).localization
    (nonZeroDivisors (MvPolynomial ℕ+ ℚ)) ChenRatFunc)

theorem ratFuncNegPDeriv_def (i : ℕ+) :
    ratFuncNegPDeriv i =
      -((MvPolynomial.pderiv i :
          Derivation ℚ (MvPolynomial ℕ+ ℚ) (MvPolynomial ℕ+ ℚ)).localization
        (nonZeroDivisors (MvPolynomial ℕ+ ℚ)) ChenRatFunc) := by
  unfold ratFuncNegPDeriv
  rfl

/-- Evaluation of `ratFuncNegPDeriv i` on a polynomial embedded in `ChenRatFunc`. -/
@[simp]
theorem ratFuncNegPDeriv_algebraMap (i : ℕ+) (P : MvPolynomial ℕ+ ℚ) :
    ratFuncNegPDeriv i (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc P) =
      -(algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (MvPolynomial.pderiv i P)) := by
  rw [ratFuncNegPDeriv_def, neg_apply, Derivation.localization_algebraMap]

/-- Action of `ratFuncNegPDeriv i` on a rational coordinate generator `chenVar j`. -/
theorem ratFuncNegPDeriv_chenVar (i j : ℕ+) :
    ratFuncNegPDeriv i (chenVar j) = if i = j then -1 else 0 := by
  rw [chenVar_eq_algebraMap, ratFuncNegPDeriv_algebraMap, MvPolynomial.pderiv_X]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Quotient rule for `ratFuncNegPDeriv i` on the multiplicative inverse of a nonzero rational
function: $\partial_i(a^{-1}) = -(\partial_i a) a^{-2}$. -/
theorem ratFuncNegPDeriv_inv {a : ChenRatFunc} (ha : a ≠ 0) (i : ℕ+) :
    ratFuncNegPDeriv i a⁻¹ = -(ratFuncNegPDeriv i a * (a ^ 2)⁻¹) := by
  have h1 : ratFuncNegPDeriv i (a * a⁻¹) = 0 := by
    rw [mul_inv_cancel₀ ha, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : a * ratFuncNegPDeriv i a⁻¹ = -(a⁻¹ * ratFuncNegPDeriv i a) :=
    eq_neg_of_add_eq_zero_left h1
  have h3 := congrArg (a⁻¹ * ·) h2
  rw [inv_mul_cancel_left₀ ha] at h3
  rw [h3, sq, mul_inv]
  ring

/-- Action of `ratFuncNegPDeriv i` on powers of a reciprocal $a^{-1}$:
$\partial_i((a^{-1})^n) = -n (\partial_i a) (a^{-1})^{n + 1}$. -/
theorem ratFuncNegPDeriv_inv_pow {a : ChenRatFunc} (ha : a ≠ 0) (i : ℕ+) (n : ℕ) :
    ratFuncNegPDeriv i (a⁻¹ ^ n) = -((n : ℚ) • (ratFuncNegPDeriv i a * a⁻¹ ^ (n + 1))) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [(ratFuncNegPDeriv i).leibniz_pow a⁻¹ (m + 1), Nat.add_sub_cancel, smul_eq_mul,
      ratFuncNegPDeriv_inv ha i, ← inv_pow, ← Nat.cast_smul_eq_nsmul ℚ (m + 1), Algebra.smul_def,
      Algebra.smul_def, pow_add a⁻¹ m 2]
    ring

/-- The negative partial derivations `ratFuncNegPDeriv i` and `ratFuncNegPDeriv j` commute on
`ChenRatFunc`. -/
theorem ratFuncNegPDeriv_comm (i j : ℕ+) (f : ChenRatFunc) :
    ratFuncNegPDeriv i (ratFuncNegPDeriv j f) = ratFuncNegPDeriv j (ratFuncNegPDeriv i f) := by
  let S := nonZeroDivisors (MvPolynomial ℕ+ ℚ)
  let Di : Derivation ℚ (MvPolynomial ℕ+ ℚ) (MvPolynomial ℕ+ ℚ) := MvPolynomial.pderiv i
  let Dj : Derivation ℚ (MvPolynomial ℕ+ ℚ) (MvPolynomial ℕ+ ℚ) := MvPolynomial.pderiv j
  have hlie_poly : ⁅Di, Dj⁆ = 0 :=
    Derivation.ext fun P ↦ by
      simp [Di, Dj, Derivation.commutator_apply, MvPolynomial.pderiv_comm i j P]
  have hlie_loc : ⁅Di.localization S ChenRatFunc, Dj.localization S ChenRatFunc⁆ = 0 := by
    rw [← Derivation.localization_lie, hlie_poly, Derivation.localization_zero]
  have hcomm := congrArg (fun D : Derivation ℚ ChenRatFunc ChenRatFunc ↦ D f) hlie_loc
  simp only [Derivation.commutator_apply, zero_apply, sub_eq_zero] at hcomm
  rw [ratFuncNegPDeriv_def, ratFuncNegPDeriv_def]
  simp only [neg_apply, map_neg, neg_neg]
  exact hcomm

/-! ### Part 2: Single-Entry Exponent Increment on `ChenIdx` -/

private lemma map_snd_set_incExp (l : List (ℕ+ × ℕ+)) (j : Fin l.length) :
    (l.set j.val ((l[j]).1 + 1, (l[j]).2)).map Prod.snd = l.map Prod.snd := by
  rw [List.map_set]
  have hval : ((l[j]).1 + 1, (l[j]).2).2 = (l.map Prod.snd)[j.val]'(by simp) := by
    simp
  rw [hval]
  exact List.set_getElem_self (by simp)

private lemma list_sum_set_add_one :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length),
      (l.set k (l[k] + 1)).sum = l.sum + 1
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by
    simp [Nat.add_right_comm]
  | _ :: rest, k + 1, hk => by
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.sum_cons,
      list_sum_set_add_one rest k hk']
    omega

/-- Increment the exponent of the `j`-th entry `(s, v)` of a Chen fraction index `idx` to
`(s + 1, v)`, preserving all variable indices and depth while increasing the weight by `1`. -/
def ChenIdx.incExp (idx : ChenIdx) (j : Fin idx.entries.length) : ChenIdx where
  entries := idx.entries.set j.val ((idx.entries[j]).1 + 1, (idx.entries[j]).2)
  nodup_vars := by
    rw [map_snd_set_incExp]
    exact idx.nodup_vars

theorem ChenIdx.incExp_entries (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).entries =
      idx.entries.set j.val ((idx.entries[j]).1 + 1, (idx.entries[j]).2) := by
  unfold ChenIdx.incExp
  rfl

private lemma chenIdx_eq_ofLists (idx : ChenIdx) :
    idx = ChenIdx.ofLists (idx.entries.map Prod.fst) (idx.entries.map Prod.snd)
      (by simp) idx.nodup_vars := by
  ext1
  rw [ChenIdx.ofLists_entries]
  induction idx.entries with
  | nil => rfl
  | cons p rest ih => exact congrArg (p :: ·) ih

private lemma chenIdx_depth_eq_length (idx : ChenIdx) :
    idx.depth = idx.entries.length := by
  conv_lhs => rw [chenIdx_eq_ofLists idx]
  rw [ChenIdx.depth_ofLists, List.length_map]

private lemma chenIdx_weight_eq_sum (idx : ChenIdx) :
    idx.weight = (idx.entries.map fun p ↦ p.1.val).sum := by
  conv_lhs => rw [chenIdx_eq_ofLists idx]
  rw [ChenIdx.weight_ofLists, List.map_map]
  rfl

@[simp]
theorem ChenIdx.incExp_entries_length (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).entries.length = idx.entries.length := by
  rw [ChenIdx.incExp_entries]
  simp

@[simp]
theorem ChenIdx.incExp_depth (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).depth = idx.depth := by
  rw [chenIdx_depth_eq_length, chenIdx_depth_eq_length, ChenIdx.incExp_entries_length]

@[simp]
theorem ChenIdx.incExp_entries_map_snd (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).entries.map Prod.snd = idx.entries.map Prod.snd := by
  rw [ChenIdx.incExp_entries]
  exact map_snd_set_incExp idx.entries j

@[simp]
theorem ChenIdx.incExp_varFinset (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).varFinset = idx.varFinset := by
  ext x
  rw [ChenIdx.mem_varFinset_iff, ChenIdx.mem_varFinset_iff, ChenIdx.incExp_entries_map_snd]

@[simp]
theorem ChenIdx.incExp_weight (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).weight = idx.weight + 1 := by
  rw [chenIdx_weight_eq_sum, chenIdx_weight_eq_sum, ChenIdx.incExp_entries, List.map_set]
  have hget : ((idx.entries[j]).1 + 1).val =
      ((idx.entries.map fun p ↦ p.1.val)[j.val]'(by simp)) + 1 := by
    simp
  rw [hget]
  exact list_sum_set_add_one (idx.entries.map fun p ↦ p.1.val) j.val (by simp)

@[simp]
theorem ChenIdx.incExp_getElem_self (idx : ChenIdx) (j : Fin idx.entries.length) :
    (idx.incExp j).entries[j.val]'(by simp) = ((idx.entries[j]).1 + 1, (idx.entries[j]).2) := by
  simp [ChenIdx.incExp_entries]

theorem ChenIdx.incExp_getElem_of_ne (idx : ChenIdx) (j : Fin idx.entries.length) {k : ℕ}
    (hk : k < idx.entries.length) (hne : k ≠ j.val) :
    (idx.incExp j).entries[k]'(by simp [hk]) = idx.entries[k] := by
  simp only [ChenIdx.incExp_entries]
  exact List.getElem_set_ne (Ne.symm hne) _

@[simp]
theorem ChenIdx.incExp_getElem_snd (idx : ChenIdx) (j : Fin idx.entries.length) (k : ℕ)
    (hk : k < idx.entries.length) :
    ((idx.incExp j).entries[k]'(by simp [hk])).2 = (idx.entries[k]).2 := by
  by_cases hkj : k = j.val
  · subst hkj
    simp
  · rw [ChenIdx.incExp_getElem_of_ne idx j hk hkj]

theorem ChenIdx.incExp_cons_zero (a v : ℕ+) (idx : ChenIdx) (hv : v ∉ idx.entries.map Prod.snd) :
    (idx.cons a v hv).incExp ⟨0, by simp⟩ = idx.cons (a + 1) v hv := by
  ext1
  rw [ChenIdx.incExp_entries]
  simp

theorem ChenIdx.incExp_cons_succ (a v : ℕ+) (idx : ChenIdx) (hv : v ∉ idx.entries.map Prod.snd)
    (j : Fin idx.entries.length) :
    (idx.cons a v hv).incExp ⟨j.val + 1, by simp⟩ =
      (idx.incExp j).cons a v (by rwa [ChenIdx.incExp_entries_map_snd]) := by
  ext1
  rw [ChenIdx.incExp_entries]
  simp [ChenIdx.incExp_entries]

/-- Action of `ChenIdx.incExp` on `ChenIdx.ofLists`: increments `s[j]` by `1` in the exponent
list. -/
theorem ChenIdx.incExp_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length) (hnodup : xs.Nodup)
    (j : Fin s.length) :
    (ChenIdx.ofLists s xs hlen hnodup).incExp
        ⟨j.val, by simp [ChenIdx.ofLists_entries, ← hlen]⟩ =
      ChenIdx.ofLists (s.set j.val (s[j] + 1)) xs (by simp [hlen]) hnodup := by
  ext1
  rw [ChenIdx.incExp_entries]
  apply List.ext_getElem
  · simp [ChenIdx.ofLists_entries, hlen]
  · intro k hk₁ hk₂
    have hks : k < s.length := by
      simpa [ChenIdx.ofLists_entries, hlen] using hk₂
    simp only [ChenIdx.ofLists_entries]
    by_cases hkj : k = j.val
    · subst hkj
      simp
    · simp [List.getElem_set_ne (Ne.symm hkj)]

/-- Exponent increments at any two positions `j₁` and `j₂` commute. -/
theorem ChenIdx.incExp_comm (idx : ChenIdx) (j₁ j₂ : Fin idx.entries.length) :
    (idx.incExp j₁).incExp ⟨j₂.val, by simp⟩ =
      (idx.incExp j₂).incExp ⟨j₁.val, by simp⟩ := by
  by_cases h12 : j₁ = j₂
  · subst h12
    rfl
  · have hval : j₁.val ≠ j₂.val := Fin.val_ne_of_ne h12
    ext1
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      have hk : k < idx.entries.length := by simpa using hk₁
      simp only [ChenIdx.incExp_entries]
      by_cases hk2 : k = j₂.val
      · subst hk2
        simp [List.getElem_set_ne hval]
      · by_cases hk1 : k = j₁.val
        · subst hk1
          simp [List.getElem_set_ne (Ne.symm hval)]
        · simp [List.getElem_set_ne (Ne.symm hk1), List.getElem_set_ne (Ne.symm hk2)]

/-- Natural-number indexed version of `ChenIdx.incExp`, returning `idx` unchanged when
`idx.entries.length ≤ j`. -/
def ChenIdx.incExpAt (idx : ChenIdx) (j : ℕ) : ChenIdx :=
  if hj : j < idx.entries.length then idx.incExp ⟨j, hj⟩ else idx

theorem ChenIdx.incExpAt_def (idx : ChenIdx) (j : ℕ) :
    idx.incExpAt j = if hj : j < idx.entries.length then idx.incExp ⟨j, hj⟩ else idx := by
  unfold ChenIdx.incExpAt
  rfl

@[simp]
theorem ChenIdx.incExpAt_of_lt (idx : ChenIdx) {j : ℕ} (hj : j < idx.entries.length) :
    idx.incExpAt j = idx.incExp ⟨j, hj⟩ := by
  rw [ChenIdx.incExpAt_def]
  simp [hj]

theorem ChenIdx.incExpAt_fin (idx : ChenIdx) (j : Fin idx.entries.length) :
    idx.incExpAt j.val = idx.incExp j :=
  idx.incExpAt_of_lt j.isLt

theorem ChenIdx.incExpAt_of_le (idx : ChenIdx) {j : ℕ} (hj : idx.entries.length ≤ j) :
    idx.incExpAt j = idx := by
  rw [ChenIdx.incExpAt_def]
  simp [not_lt_of_ge hj]

@[simp]
theorem ChenIdx.incExpAt_entries_length (idx : ChenIdx) (j : ℕ) :
    (idx.incExpAt j).entries.length = idx.entries.length := by
  rw [ChenIdx.incExpAt_def]
  split_ifs <;> simp

@[simp]
theorem ChenIdx.incExpAt_depth (idx : ChenIdx) (j : ℕ) :
    (idx.incExpAt j).depth = idx.depth := by
  rw [ChenIdx.incExpAt_def]
  split_ifs <;> simp

@[simp]
theorem ChenIdx.incExpAt_varFinset (idx : ChenIdx) (j : ℕ) :
    (idx.incExpAt j).varFinset = idx.varFinset := by
  rw [ChenIdx.incExpAt_def]
  split_ifs <;> simp

/-- Natural-number indexed exponent increments commute unconditionally. -/
theorem ChenIdx.incExpAt_comm (idx : ChenIdx) (j₁ j₂ : ℕ) :
    (idx.incExpAt j₁).incExpAt j₂ = (idx.incExpAt j₂).incExpAt j₁ := by
  by_cases h1 : j₁ < idx.entries.length
  · by_cases h2 : j₂ < idx.entries.length
    · have h2' : j₂ < (idx.incExp ⟨j₁, h1⟩).entries.length := by simp [h2]
      have h1' : j₁ < (idx.incExp ⟨j₂, h2⟩).entries.length := by simp [h1]
      rw [idx.incExpAt_of_lt h1, (idx.incExp ⟨j₁, h1⟩).incExpAt_of_lt h2',
        idx.incExpAt_of_lt h2, (idx.incExp ⟨j₂, h2⟩).incExpAt_of_lt h1']
      exact idx.incExp_comm ⟨j₁, h1⟩ ⟨j₂, h2⟩
    · have h2le : idx.entries.length ≤ j₂ := Nat.le_of_not_lt h2
      rw [idx.incExpAt_of_le h2le, idx.incExpAt_of_lt h1,
        (idx.incExp ⟨j₁, h1⟩).incExpAt_of_le (by simp [h2le])]
  · have h1le : idx.entries.length ≤ j₁ := Nat.le_of_not_lt h1
    rw [idx.incExpAt_of_le h1le, (idx.incExpAt j₂).incExpAt_of_le (by simp [h1le])]

/-! ### Part 3: Explicit Action of `ratFuncNegPDeriv` on `chenEval` -/

private lemma pderiv_chenTailSumPoly (idx : ChenIdx) (i : ℕ+) :
    MvPolynomial.pderiv i (chenTailSumPoly idx.entries) =
      if i ∈ idx.varFinset then 1 else 0 := by
  rw [chenTailSumPoly_eq_sum_varFinset, map_sum]
  split_ifs with hi
  · exact (Finset.sum_eq_single i (fun j _ hne ↦ MvPolynomial.pderiv_X_of_ne hne)
      (fun hnot ↦ (hnot hi).elim)).trans (MvPolynomial.pderiv_X_self i)
  · exact Finset.sum_eq_zero fun j hj ↦ MvPolynomial.pderiv_X_of_ne (ne_of_mem_of_not_mem hj hi)

private lemma chenTailSumPoly_eq_of_map_snd_eq {l₁ l₂ : List (ℕ+ × ℕ+)}
    (h : l₁.map Prod.snd = l₂.map Prod.snd) :
    chenTailSumPoly l₁ = chenTailSumPoly l₂ := by
  have h1 : (l₁.map fun p : ℕ+ × ℕ+ ↦ (MvPolynomial.X p.2 : MvPolynomial ℕ+ ℚ)) =
      (l₁.map Prod.snd).map MvPolynomial.X := by
    rw [List.map_map]; rfl
  have h2 : (l₂.map fun p : ℕ+ × ℕ+ ↦ (MvPolynomial.X p.2 : MvPolynomial ℕ+ ℚ)) =
      (l₂.map Prod.snd).map MvPolynomial.X := by
    rw [List.map_map]; rfl
  rw [chenTailSumPoly_def, chenTailSumPoly_def, h1, h2, h]

private lemma ratFuncNegPDeriv_tailInvPow {idx : ChenIdx} (hne : idx.entries ≠ []) (i : ℕ+)
    (a : ℕ) :
    ratFuncNegPDeriv i
        ((algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenTailSumPoly idx.entries))⁻¹ ^ a) =
      if i ∈ idx.varFinset then
        (a : ℚ) •
          (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenTailSumPoly idx.entries))⁻¹ ^ (a + 1)
      else 0 := by
  have hT : algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenTailSumPoly idx.entries) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr
      (chenTailSumPoly_ne_zero hne)
  rw [ratFuncNegPDeriv_inv_pow hT i a, ratFuncNegPDeriv_algebraMap, pderiv_chenTailSumPoly]
  split_ifs with hi
  · simp only [map_one, neg_mul, one_mul, Algebra.smul_def]
    ring
  · simp

/-- If a variable $x_i$ does not occur in `idx`, then $\partial_i(\mathrm{chenEval}\,\mathrm{idx})
= 0$. -/
theorem ratFuncNegPDeriv_chenEval_of_notMem {idx : ChenIdx} {i : ℕ+} (hi : i ∉ idx.varFinset) :
    ratFuncNegPDeriv i (chenEval idx) = 0 := by
  rcases idx with ⟨l, hl⟩
  induction l with
  | nil =>
    change ratFuncNegPDeriv i (chenEval ChenIdx.empty) = 0
    rw [chenEval_empty, Derivation.map_one_eq_zero]
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    have hrest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hl).2
    have hv : v ∉ rest.map Prod.snd := (List.nodup_cons.mp hl).1
    let idx' : ChenIdx := ⟨rest, hrest⟩
    have hcons : (⟨(a, v) :: rest, hl⟩ : ChenIdx) = idx'.cons a v hv := rfl
    rw [hcons] at hi ⊢
    have hi_rest : i ∉ idx'.varFinset := fun hm ↦ hi (by simp [hm])
    rw [chenEval_cons, (ratFuncNegPDeriv i).leibniz, smul_eq_mul, smul_eq_mul,
      ih hrest hi_rest, mul_zero, zero_add]
    have h0 := ratFuncNegPDeriv_tailInvPow (idx := idx'.cons a v hv) (by simp) i a.val
    simp only [hi, ↓reduceIte] at h0
    change chenEval idx' *
        ratFuncNegPDeriv i
          ((algebraMap _ ChenRatFunc (chenTailSumPoly (idx'.cons a v hv).entries))⁻¹ ^ a.val) = 0
    rw [h0, mul_zero]

/-- Explicit partial derivative of a Chen fraction with respect to its $r$-th variable $x_{i_r}$:
$\partial_{i_r} \binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}} =
\sum_{j \le r} s_j \binom{s_1, \dots, s_j + 1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}}$. -/
theorem ratFuncNegPDeriv_chenEval_of_eq {idx : ChenIdx} (r : Fin idx.entries.length) :
    ratFuncNegPDeriv (idx.entries[r]).2 (chenEval idx) =
      ∑ j : Fin idx.entries.length,
        if j.val ≤ r.val then ((idx.entries[j]).1.val : ℚ) • chenEval (idx.incExp j) else 0 := by
  rcases idx with ⟨l, hl⟩
  induction l with
  | nil => exact Fin.elim0 r
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    have hrest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hl).2
    have hv : v ∉ rest.map Prod.snd := (List.nodup_cons.mp hl).1
    let idx' : ChenIdx := ⟨rest, hrest⟩
    let idx₀ : ChenIdx := ⟨(a, v) :: rest, hl⟩
    have hcons : idx₀ = idx'.cons a v hv := rfl
    have hmem₀ : (((a, v) :: rest)[r]).2 ∈ idx₀.varFinset :=
      ChenIdx.mem_varFinset_iff.mpr (List.mem_map_of_mem (List.getElem_mem r.isLt))
    have hinc0 : idx₀.incExp 0 = idx'.cons (a + 1) v hv := by
      ext1
      rw [ChenIdx.incExp_entries]
      rfl
    have hhead :
        chenEval idx' *
          ratFuncNegPDeriv (((a, v) :: rest)[r]).2
            ((algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
              (chenTailSumPoly ((a, v) :: rest)))⁻¹ ^ a.val) =
          (a.val : ℚ) • chenEval (idx'.cons (a + 1) v hv) := by
      have hd := ratFuncNegPDeriv_tailInvPow (idx := idx₀) (List.cons_ne_nil _ _)
        (((a, v) :: rest)[r]).2 a.val
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hmem₀).elim] at hd
      dsimp only [idx₀] at hd
      rw [hd, mul_smul_comm, mul_comm (chenEval idx')]
      congr 1
      rw [chenEval_cons]
      rfl
    have heval₀ : chenEval idx₀ =
        (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
          (chenTailSumPoly ((a, v) :: rest)))⁻¹ ^ a.val * chenEval idx' := by
      rw [hcons, chenEval_cons]
    change ratFuncNegPDeriv (((a, v) :: rest)[r]).2 (chenEval idx₀) =
      ∑ j : Fin (rest.length + 1),
        if j.val ≤ r.val then
          ((((a, v) :: rest)[j]).1.val : ℚ) • chenEval (idx₀.incExp j)
        else 0
    rw [heval₀, (ratFuncNegPDeriv (((a, v) :: rest)[r]).2).leibniz,
      smul_eq_mul, smul_eq_mul, add_comm, hhead]
    cases r using Fin.cases with
    | zero =>
      have hv_not : v ∉ idx'.varFinset := by
        simpa [ChenIdx.mem_varFinset_iff] using hv
      have htail0 : ratFuncNegPDeriv v (chenEval idx') = 0 :=
        ratFuncNegPDeriv_chenEval_of_notMem hv_not
      change (a.val : ℚ) • chenEval (idx'.cons (a + 1) v hv) +
          (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
            (chenTailSumPoly ((a, v) :: rest)))⁻¹ ^ a.val *
            ratFuncNegPDeriv v (chenEval idx') = _
      rw [htail0, mul_zero, add_zero, Fin.sum_univ_succ]
      have hrest0 :
          (∑ x : Fin rest.length,
            if x.succ.val ≤ (0 : Fin (rest.length + 1)).val then
              ((((a, v) :: rest)[x.succ]).1.val : ℚ) • chenEval (idx₀.incExp x.succ)
            else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [hrest0, add_zero, hinc0]
      simp
    | succ r' =>
      have hr_eq : (((a, v) :: rest)[r'.succ]).2 = (idx'.entries[r']).2 := rfl
      rw [hr_eq, ih hrest r', Finset.mul_sum, Fin.sum_univ_succ, hinc0]
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      simp only [Fin.val_succ, Nat.succ_le_succ_iff]
      split_ifs with hj'
      · rw [mul_smul_comm]
        congr 1
        have hinc : idx₀.incExp j'.succ =
            (idx'.incExp j').cons a v (by rwa [ChenIdx.incExp_entries_map_snd]) := by
          ext1
          rw [ChenIdx.incExp_entries]
          simp [idx₀, idx', ChenIdx.incExp_entries]
        rw [hinc, chenEval_cons]
        have hpoly : chenTailSumPoly ((a, v) :: (idx'.incExp j').entries) =
            chenTailSumPoly ((a, v) :: rest) :=
          chenTailSumPoly_eq_of_map_snd_eq (by
            simp only [List.map_cons, ChenIdx.incExp_entries_map_snd]
            rfl)
        rw [hpoly]
      · simp

/-- Applying `ratFuncNegPDeriv i` to any basis Chen fraction lands in `ChenFractionSpace`. -/
theorem ratFuncNegPDeriv_chenEval_mem (i : ℕ+) (idx : ChenIdx) :
    ratFuncNegPDeriv i (chenEval idx) ∈ ChenFractionSpace := by
  by_cases hi : i ∈ idx.varFinset
  · have hmem : i ∈ idx.entries.map Prod.snd := ChenIdx.mem_varFinset_iff.mp hi
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    let r : Fin idx.entries.length := ⟨k, by simpa using hk⟩
    have hget' : (idx.entries[r]).2 = i := by simpa [r] using hget
    rw [← hget', ratFuncNegPDeriv_chenEval_of_eq r]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (chenEval_mem_chenFractionSpace _)
    · exact Submodule.zero_mem _
  · rw [ratFuncNegPDeriv_chenEval_of_notMem hi]
    exact Submodule.zero_mem _

/-- The subspace `ChenFractionSpace` is closed under every negative partial derivation
`ratFuncNegPDeriv i`. -/
theorem ratFuncNegPDeriv_mem_chenFractionSpace (i : ℕ+) {f : ChenRatFunc}
    (hf : f ∈ ChenFractionSpace) :
    ratFuncNegPDeriv i f ∈ ChenFractionSpace := by
  rw [chenFractionSpace_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨idx, rfl⟩
    exact ratFuncNegPDeriv_chenEval_mem i idx
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [Derivation.map_smul]
    exact Submodule.smul_mem _ c ihx

/-! ### Part 4: Restricted Partial Derivations `chenPartial` on `ChenFractionSpace` -/

/-- The $\mathbb{Q}$-linear partial derivation $\partial_i : \mathbb{Q} F^{\mathrm{Ch}} \to
\mathbb{Q} F^{\mathrm{Ch}}$ for $i \in \mathbb{N}$, equal to `0` at $i = 0$ and to the restriction
of `ratFuncNegPDeriv ⟨i, hi⟩` for $i > 0$. -/
noncomputable def chenPartial (i : ℕ) : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace :=
  if hi : 0 < i then
    { toFun := fun f ↦
        ⟨ratFuncNegPDeriv ⟨i, hi⟩ f.1,
          ratFuncNegPDeriv_mem_chenFractionSpace ⟨i, hi⟩ f.2⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (ratFuncNegPDeriv ⟨i, hi⟩) f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (Derivation.map_smul (ratFuncNegPDeriv ⟨i, hi⟩) c f.1) }
  else 0

theorem chenPartial_def (i : ℕ) :
    chenPartial i =
      if hi : 0 < i then
        { toFun := fun f ↦
            ⟨ratFuncNegPDeriv ⟨i, hi⟩ f.1,
              ratFuncNegPDeriv_mem_chenFractionSpace ⟨i, hi⟩ f.2⟩
          map_add' := fun f g ↦ Subtype.ext (map_add (ratFuncNegPDeriv ⟨i, hi⟩) f.1 g.1)
          map_smul' := fun c f ↦
            Subtype.ext (Derivation.map_smul (ratFuncNegPDeriv ⟨i, hi⟩) c f.1) }
      else 0 := by
  unfold chenPartial
  rfl

@[simp]
theorem chenPartial_zero : chenPartial 0 = 0 := by
  rw [chenPartial_def]
  simp

theorem coe_chenPartial_pos {i : ℕ} (hi : 0 < i) (f : ChenFractionSpace) :
    ((chenPartial i f : ChenFractionSpace) : ChenRatFunc) = ratFuncNegPDeriv ⟨i, hi⟩ f := by
  rw [chenPartial_def]
  simp [hi]

/-- Coercion compatibility of `chenPartial i.val` with `ratFuncNegPDeriv i` for `i : ℕ+`. -/
@[simp]
theorem coe_chenPartial_succ (i : ℕ+) (f : ChenFractionSpace) :
    ((chenPartial i.val f : ChenFractionSpace) : ChenRatFunc) = ratFuncNegPDeriv i f := by
  rw [coe_chenPartial_pos i.pos]
  congr

@[simp]
theorem chenPartial_chenFrac_empty (i : ℕ) : chenPartial i (chenFrac ChenIdx.empty) = 0 := by
  by_cases hi : 0 < i
  · apply Subtype.ext
    rw [coe_chenPartial_pos hi, coe_chenFrac, chenEval_empty, Derivation.map_one_eq_zero,
      Submodule.coe_zero]
  · have hi0 : i = 0 := Nat.eq_zero_of_not_pos hi
    subst hi0
    simp

/-- Every partial derivation `chenPartial i` annihilates the unit element `1`. -/
theorem chenPartial_one (i : ℕ) : chenPartial i 1 = 0 := by
  rw [one_eq_chenFrac_empty, chenPartial_chenFrac_empty]

/-- Elementwise commutativity of `chenPartial i` and `chenPartial j`. -/
theorem chenPartial_comm_apply (i j : ℕ) (f : ChenFractionSpace) :
    chenPartial i (chenPartial j f) = chenPartial j (chenPartial i f) := by
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · apply Subtype.ext
      rw [coe_chenPartial_pos hi, coe_chenPartial_pos hj, coe_chenPartial_pos hj,
        coe_chenPartial_pos hi]
      exact ratFuncNegPDeriv_comm ⟨i, hi⟩ ⟨j, hj⟩ f
    · have hj0 : j = 0 := Nat.eq_zero_of_not_pos hj
      subst hj0
      simp
  · have hi0 : i = 0 := Nat.eq_zero_of_not_pos hi
    subst hi0
    simp

/-- Linear-map commutativity of `chenPartial i` and `chenPartial j`. -/
theorem chenPartial_comm (i j : ℕ) :
    chenPartial i ∘ₗ chenPartial j = chenPartial j ∘ₗ chenPartial i :=
  LinearMap.ext fun f ↦ chenPartial_comm_apply i j f

/-- `chenPartial i.val` vanishes on `chenFrac idx` when $i \notin \mathrm{idx.varFinset}$. -/
theorem chenPartial_chenFrac_of_notMem {idx : ChenIdx} {i : ℕ+} (hi : i ∉ idx.varFinset) :
    chenPartial i.val (chenFrac idx) = 0 := by
  apply Subtype.ext
  rw [coe_chenPartial_succ, coe_chenFrac, ratFuncNegPDeriv_chenEval_of_notMem hi,
    Submodule.coe_zero]

/-- Explicit action of `chenPartial` at the $r$-th variable of `chenFrac idx`. -/
theorem chenPartial_chenFrac_of_eq (idx : ChenIdx) (r : Fin idx.entries.length) :
    chenPartial (idx.entries[r]).2.val (chenFrac idx) =
      ∑ j : Fin idx.entries.length,
        if j.val ≤ r.val then ((idx.entries[j]).1.val : ℚ) • chenFrac (idx.incExp j) else 0 := by
  apply Subtype.ext
  rw [coe_chenPartial_succ, coe_chenFrac, ratFuncNegPDeriv_chenEval_of_eq r,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [Submodule.coe_smul_of_tower, coe_chenFrac]
  · rfl

/-- Every basis index `idx'` in the `chenBasis` support of `chenPartial i (chenFrac idx)` has the
form `idx.incExp j` for some `j : Fin idx.entries.length`. -/
theorem exists_incExp_of_chenBasis_repr_chenPartial_ne_zero {i : ℕ} {idx idx' : ChenIdx}
    (h : (chenBasis.repr (chenPartial i (chenFrac idx))) idx' ≠ 0) :
    ∃ j : Fin idx.entries.length, idx' = idx.incExp j := by
  by_cases hi : 0 < i
  · let ip : ℕ+ := ⟨i, hi⟩
    have hip : ip.val = i := rfl
    by_cases hmem : ip ∈ idx.varFinset
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (ChenIdx.mem_varFinset_iff.mp hmem)
      let r : Fin idx.entries.length := ⟨k, by simpa using hk⟩
      have hr : (idx.entries[r]).2.val = i := by
        have hget' : (idx.entries[r]).2 = ip := by simpa [r] using hget
        rw [hget', hip]
      rw [← hr, chenPartial_chenFrac_of_eq idx r, ← Finsupp.lapply_apply (R := ℚ),
        map_sum, map_sum] at h
      by_contra hall
      push Not at hall
      refine h (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [Finsupp.lapply_apply]
      split_ifs
      · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply]
        change ((idx.entries[j]).1.val : ℚ) *
            (chenBasis.repr (chenBasis (idx.incExp j))) idx' = 0
        rw [chenBasis.repr_self]
        simp [hall j]
      · simp
    · rw [← hip, chenPartial_chenFrac_of_notMem hmem] at h
      simp at h
  · have hi0 : i = 0 := Nat.eq_zero_of_not_pos hi
    subst hi0
    simp at h

/-- Variable-support invariance of `chenPartial`: every basis term occurring with nonzero
coefficient in `chenPartial i (chenFrac idx)` has the exact same variable set as `idx`. -/
theorem chenBasis_repr_chenPartial_varFinset_subset (i : ℕ) (idx idx' : ChenIdx)
    (h : (chenBasis.repr (chenPartial i (chenFrac idx))) idx' ≠ 0) :
    idx'.varFinset = idx.varFinset := by
  rcases exists_incExp_of_chenBasis_repr_chenPartial_ne_zero h with ⟨j, rfl⟩
  exact idx.incExp_varFinset j

/-- Depth invariance of `chenPartial`: every basis term occurring with nonzero coefficient in
`chenPartial i (chenFrac idx)` has the same depth as `idx`. -/
theorem chenBasis_repr_chenPartial_depth_eq (i : ℕ) (idx idx' : ChenIdx)
    (h : (chenBasis.repr (chenPartial i (chenFrac idx))) idx' ≠ 0) :
    idx'.depth = idx.depth := by
  rcases exists_incExp_of_chenBasis_repr_chenPartial_ne_zero h with ⟨j, rfl⟩
  exact idx.incExp_depth j

/-- Weight shift of `chenPartial` on basis elements: every basis term occurring with nonzero
coefficient in `chenPartial i (chenFrac idx)` has weight `idx.weight + 1`. -/
theorem chenBasis_repr_chenPartial_weight_eq (i : ℕ) (idx idx' : ChenIdx)
    (h : (chenBasis.repr (chenPartial i (chenFrac idx))) idx' ≠ 0) :
    idx'.weight = idx.weight + 1 := by
  rcases exists_incExp_of_chenBasis_repr_chenPartial_ne_zero h with ⟨j, rfl⟩
  exact idx.incExp_weight j

/-- Leibniz product rule for `chenPartial i` whenever a product of two elements of
`ChenFractionSpace` in `ChenRatFunc` again belongs to `ChenFractionSpace`. -/
theorem coe_chenPartial_mul {f g h : ChenFractionSpace} (i : ℕ)
    (hmul : (f : ChenRatFunc) * (g : ChenRatFunc) = (h : ChenRatFunc)) :
    ((chenPartial i h : ChenFractionSpace) : ChenRatFunc) =
      (chenPartial i f : ChenRatFunc) * (g : ChenRatFunc) +
        (f : ChenRatFunc) * (chenPartial i g : ChenRatFunc) := by
  by_cases hi : 0 < i
  · rw [coe_chenPartial_pos hi, coe_chenPartial_pos hi, coe_chenPartial_pos hi, ← hmul,
      (ratFuncNegPDeriv ⟨i, hi⟩).leibniz, smul_eq_mul, smul_eq_mul]
    ring
  · have hi0 : i = 0 := Nat.eq_zero_of_not_pos hi
    subst hi0
    simp

/-! ### Part 5: Homogeneous Weight Grading of `ChenFractionSpace` -/

/-- A Chen index has weight `0` if and only if it is the empty index `ChenIdx.empty`. -/
@[simp]
theorem ChenIdx.weight_eq_zero_iff {idx : ChenIdx} :
    idx.weight = 0 ↔ idx = ChenIdx.empty := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ ChenIdx.weight_empty⟩
  rw [chenIdx_weight_eq_sum] at hw
  rcases idx with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons p rest =>
    have hpos : 0 < p.1.val := p.1.pos
    simp only [List.map_cons, List.sum_cons] at hw
    omega

/-- The homogeneous weight-$m$ subspace $\mathbb{Q} F_m \subseteq \mathbb{Q} F^{\mathrm{Ch}}$
spanned by all Chen fractions `chenFrac idx` with `idx.weight = m`. -/
noncomputable def chenWeightSubmodule (m : ℕ) : Submodule ℚ ChenFractionSpace :=
  Submodule.span ℚ {f | ∃ idx : ChenIdx, idx.weight = m ∧ f = chenFrac idx}

theorem chenWeightSubmodule_def (m : ℕ) :
    chenWeightSubmodule m =
      Submodule.span ℚ {f | ∃ idx : ChenIdx, idx.weight = m ∧ f = chenFrac idx} := by
  unfold chenWeightSubmodule
  rfl

/-- Every basis Chen fraction `chenFrac idx` belongs to `chenWeightSubmodule idx.weight`. -/
theorem chenFrac_mem_chenWeightSubmodule (idx : ChenIdx) :
    chenFrac idx ∈ chenWeightSubmodule idx.weight := by
  rw [chenWeightSubmodule_def]
  exact Submodule.subset_span ⟨idx, rfl, rfl⟩

/-- Weight-`0` component characterization: $\mathbb{Q} F_0 = \mathbb{Q} \cdot 1$. -/
theorem chenWeightSubmodule_zero_eq_span_one :
    chenWeightSubmodule 0 = Submodule.span ℚ {(1 : ChenFractionSpace)} := by
  rw [chenWeightSubmodule_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred, ChenIdx.weight_eq_zero_iff, Set.mem_singleton_iff, exists_eq_left,
    one_eq_chenFrac_empty]

/-- The unit element `1` belongs to `chenWeightSubmodule 0`. -/
theorem one_mem_chenWeightSubmodule_zero :
    (1 : ChenFractionSpace) ∈ chenWeightSubmodule 0 := by
  rw [chenWeightSubmodule_zero_eq_span_one]
  exact Submodule.mem_span_singleton_self 1

/-- Coordinate characterization of `chenWeightSubmodule m`: an element `f` has homogeneous weight
`m` if and only if every basis index in its `chenBasis` expansion has weight `m`. -/
@[simp]
theorem mem_chenWeightSubmodule_iff {m : ℕ} {f : ChenFractionSpace} :
    f ∈ chenWeightSubmodule m ↔
      ∀ idx : ChenIdx, (chenBasis.repr f) idx ≠ 0 → idx.weight = m := by
  refine ⟨fun hf ↦ ?_, fun hcoord ↦ ?_⟩
  · rw [chenWeightSubmodule_def] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨idx₀, hw, rfl⟩
      intro idx hne
      change (chenBasis.repr (chenBasis idx₀)) idx ≠ 0 at hne
      rw [chenBasis.repr_self] at hne
      have heq : idx = idx₀ := by
        by_contra hne_idx
        exact hne (by simp [hne_idx])
      rw [heq, hw]
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro idx hne
      rw [map_add, Finsupp.coe_add, Pi.add_apply] at hne
      by_cases hx0 : (chenBasis.repr x) idx = 0
      · rw [hx0, zero_add] at hne
        exact ihy idx hne
      · exact ihx idx hx0
    | smul c x _ ihx =>
      intro idx hne
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hne
      exact ihx idx (right_ne_zero_of_mul hne)
  · have hlin := chenBasis.linearCombination_repr f
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [← hlin]
    refine Submodule.sum_mem _ fun idx hidx ↦ ?_
    have hw : idx.weight = m := hcoord idx (Finsupp.mem_support_iff.mp hidx)
    rw [← hw]
    exact Submodule.smul_mem _ _ (chenFrac_mem_chenWeightSubmodule idx)

/-- The homogeneous weight subspaces `chenWeightSubmodule` form an internal direct sum
decomposition $\mathbb{Q} F^{\mathrm{Ch}} = \bigoplus_{m \ge 0} \mathbb{Q} F_m$. -/
theorem directSum_isInternal_chenWeightSubmodule :
    DirectSum.IsInternal chenWeightSubmodule := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro m
    rw [disjoint_iff, eq_bot_iff]
    let K : Submodule ℚ ChenFractionSpace :=
      { carrier := {y | ∀ idx : ChenIdx, idx.weight = m → (chenBasis.repr y) idx = 0}
        add_mem' := fun {a b} ha hb idx hw ↦ by simp [ha idx hw, hb idx hw]
        zero_mem' := fun _ _ ↦ by simp
        smul_mem' := fun c {a} ha idx hw ↦ by simp [ha idx hw] }
    have hle : (⨆ (n : ℕ) (_ : n ≠ m), chenWeightSubmodule n) ≤ K := by
      refine iSup_le fun n ↦ iSup_le fun hnm y hy idx hwm ↦ ?_
      by_contra hne
      exact hnm ((mem_chenWeightSubmodule_iff.mp hy idx hne).symm.trans hwm)
    intro x ⟨hxm, hxother⟩
    have hxK : x ∈ K := hle hxother
    rw [Submodule.mem_bot]
    apply chenBasis.repr.injective
    ext idx
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hwm : idx.weight = m
    · exact hxK idx hwm
    · by_contra hne
      exact hwm (mem_chenWeightSubmodule_iff.mp hxm idx hne)
  · rw [eq_top_iff]
    intro x _
    have hlin := chenBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [← hlin]
    refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem idx.weight (chenFrac_mem_chenWeightSubmodule idx)

/-- Every partial derivation `chenPartial i` maps `chenWeightSubmodule m` into
`chenWeightSubmodule (m + 1)`. -/
theorem chenPartial_mem_chenWeightSubmodule (i : ℕ) {m : ℕ} {f : ChenFractionSpace}
    (hf : f ∈ chenWeightSubmodule m) :
    chenPartial i f ∈ chenWeightSubmodule (m + 1) := by
  rw [chenWeightSubmodule_def] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨idx, rfl, rfl⟩
    rw [mem_chenWeightSubmodule_iff]
    intro idx' hne
    exact chenBasis_repr_chenPartial_weight_eq i idx idx' hne
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ihx

/-! ### Part 6: Difference Derivations and Differential Generation of Chen Fractions -/

/-- The difference derivation $d_{i, j} = \partial_i - \partial_j$ on `ChenFractionSpace`. -/
noncomputable def chenDiffDeriv (i j : ℕ) : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace :=
  chenPartial i - chenPartial j

theorem chenDiffDeriv_def (i j : ℕ) :
    chenDiffDeriv i j = chenPartial i - chenPartial j := by
  unfold chenDiffDeriv
  rfl

@[simp]
theorem chenDiffDeriv_apply (i j : ℕ) (f : ChenFractionSpace) :
    chenDiffDeriv i j f = chenPartial i f - chenPartial j f := by
  rw [chenDiffDeriv_def, LinearMap.sub_apply]

@[simp]
theorem chenDiffDeriv_zero_right (i : ℕ) : chenDiffDeriv i 0 = chenPartial i := by
  simp [chenDiffDeriv_def]

@[simp]
theorem chenDiffDeriv_self (i : ℕ) : chenDiffDeriv i i = 0 := by
  simp [chenDiffDeriv_def]

theorem chenDiffDeriv_one (i j : ℕ) : chenDiffDeriv i j 1 = 0 := by
  simp

/-- Elementwise commutativity of any two difference derivations `chenDiffDeriv i₁ j₁` and
`chenDiffDeriv i₂ j₂`. -/
theorem chenDiffDeriv_comm_apply (i₁ j₁ i₂ j₂ : ℕ) (f : ChenFractionSpace) :
    chenDiffDeriv i₁ j₁ (chenDiffDeriv i₂ j₂ f) =
      chenDiffDeriv i₂ j₂ (chenDiffDeriv i₁ j₁ f) := by
  simp only [chenDiffDeriv_apply, map_sub, chenPartial_comm_apply i₁ i₂,
    chenPartial_comm_apply i₁ j₂, chenPartial_comm_apply j₁ i₂, chenPartial_comm_apply j₁ j₂]
  abel

/-- Any two difference derivations `chenDiffDeriv i₁ j₁` and `chenDiffDeriv i₂ j₂` commute under
linear composition. -/
theorem chenDiffDeriv_comm (i₁ j₁ i₂ j₂ : ℕ) :
    chenDiffDeriv i₁ j₁ ∘ₗ chenDiffDeriv i₂ j₂ =
      chenDiffDeriv i₂ j₂ ∘ₗ chenDiffDeriv i₁ j₁ :=
  LinearMap.ext fun f ↦ chenDiffDeriv_comm_apply i₁ j₁ i₂ j₂ f

/-- Single-exponent raising identity for `chenDiffDeriv`: applying $d_{i_r, i_{r - 1}}$ (with
$i_0 = 0$) to `chenFrac idx` isolates the $r$-th summand $s_r \cdot \mathrm{chenFrac}(\mathrm{idx}
.\mathrm{incExp}\, r)$. -/
theorem chenDiffDeriv_chenFrac_step (idx : ChenIdx) (r : Fin idx.entries.length) :
    chenDiffDeriv (idx.entries[r]).2.val
        (if h : 0 < r.val then (idx.entries[r.val - 1]).2.val else 0) (chenFrac idx) =
      ((idx.entries[r]).1.val : ℚ) • chenFrac (idx.incExp r) := by
  by_cases hr : 0 < r.val
  · let rPrev : Fin idx.entries.length := ⟨r.val - 1, by omega⟩
    simp only [hr, ↓reduceDIte]
    rw [chenDiffDeriv_apply, chenPartial_chenFrac_of_eq idx r,
      show (idx.entries[r.val - 1]).2.val = (idx.entries[rPrev]).2.val from rfl,
      chenPartial_chenFrac_of_eq idx rPrev, ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single r (fun j _ hjr ↦ ?_) (fun hnot ↦
      (hnot (Finset.mem_univ r)).elim)).trans ?_
    · have hj_iff : j.val ≤ r.val ↔ j.val ≤ rPrev.val := by
        have hjne : j.val ≠ r.val := Fin.val_ne_of_ne hjr
        dsimp only [rPrev]
        omega
      by_cases hle : j.val ≤ r.val
      · have hle' : j.val ≤ rPrev.val := hj_iff.mp hle
        simp [hle, hle']
      · have hle' : ¬ j.val ≤ rPrev.val := mt hj_iff.mpr hle
        simp [hle, hle']
    · have hnot : ¬ r.val ≤ rPrev.val := by
        dsimp only [rPrev]
        omega
      simp [hnot]
  · have hr0 : r.val = 0 := Nat.eq_zero_of_not_pos hr
    simp only [hr, ↓reduceDIte]
    rw [chenDiffDeriv_zero_right, chenPartial_chenFrac_of_eq idx r]
    refine (Finset.sum_eq_single r (fun j _ hjr ↦ ?_) (fun hnot ↦
      (hnot (Finset.mem_univ r)).elim)).trans ?_
    · have hjne : j.val ≠ 0 := hr0 ▸ Fin.val_ne_of_ne hjr
      have hnot : ¬ j.val ≤ r.val := by omega
      simp [hnot]
    · simp

/-- Telescoping sum expressing $\partial_{i_r}$ along a variable list `xs` as the sum of adjacent
difference derivations $d_{i_j, i_{j - 1}}$ (with $i_0 = 0$). -/
theorem chenPartial_eq_sum_chenDiffDeriv (xs : List ℕ+) (r : Fin xs.length) :
    chenPartial (xs[r]).val =
      ∑ j : Fin (r.val + 1),
        chenDiffDeriv (xs[j.val]'(by omega)).val
          (if h : 0 < j.val then (xs[j.val - 1]'(by omega)).val else 0) := by
  rcases r with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    simp
  | succ m ih =>
    have hm : m < xs.length := Nat.lt_of_succ_lt hn
    have hstep :
        (∑ j : Fin (m + 1 + 1),
          chenDiffDeriv (xs[j.val]'(by omega)).val
            (if h : 0 < j.val then (xs[j.val - 1]'(by omega)).val else 0)) =
        (∑ j : Fin (m + 1),
          chenDiffDeriv (xs[j.val]'(by omega)).val
            (if h : 0 < j.val then (xs[j.val - 1]'(by omega)).val else 0)) +
          chenDiffDeriv (xs[m + 1]).val (xs[m]).val := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    change chenPartial (xs[m + 1]).val =
      ∑ j : Fin (m + 1 + 1),
        chenDiffDeriv (xs[j.val]'(by omega)).val
          (if h : 0 < j.val then (xs[j.val - 1]'(by omega)).val else 0)
    rw [hstep, ← ih hm]
    exact LinearMap.ext fun f ↦ by simp [chenDiffDeriv_apply]

/-- Consecutive-integer telescoping sum $\partial_i = \sum_{j = 0}^{i - 1} d_{j + 1, j}$. -/
theorem chenPartial_eq_sum_consecutive_chenDiffDeriv (i : ℕ) :
    chenPartial i = ∑ j ∈ Finset.range i, chenDiffDeriv (j + 1) j := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact LinearMap.ext fun f ↦ by simp [chenDiffDeriv_apply]

/-- The unit-exponent Chen index $\binom{1, \dots, 1}{x_{i_1}, \dots, x_{i_k}}$ associated to a
nodup list `xs` of variable indices. -/
def ChenIdx.unitOfVars (xs : List ℕ+) (hnodup : xs.Nodup) : ChenIdx :=
  ChenIdx.ofLists (List.replicate xs.length 1) xs (by simp) hnodup

theorem ChenIdx.unitOfVars_def (xs : List ℕ+) (hnodup : xs.Nodup) :
    ChenIdx.unitOfVars xs hnodup =
      ChenIdx.ofLists (List.replicate xs.length 1) xs (by simp) hnodup := by
  unfold ChenIdx.unitOfVars
  rfl

@[simp]
theorem ChenIdx.unitOfVars_entries (xs : List ℕ+) (hnodup : xs.Nodup) :
    (ChenIdx.unitOfVars xs hnodup).entries = List.zip (List.replicate xs.length 1) xs := by
  rw [ChenIdx.unitOfVars_def, ChenIdx.ofLists_entries]

@[simp]
theorem ChenIdx.unitOfVars_depth (xs : List ℕ+) (hnodup : xs.Nodup) :
    (ChenIdx.unitOfVars xs hnodup).depth = xs.length := by
  simp [ChenIdx.unitOfVars_def]

@[simp]
theorem ChenIdx.unitOfVars_weight (xs : List ℕ+) (hnodup : xs.Nodup) :
    (ChenIdx.unitOfVars xs hnodup).weight = xs.length := by
  simp [ChenIdx.unitOfVars_def]

@[simp]
theorem ChenIdx.unitOfVars_varFinset (xs : List ℕ+) (hnodup : xs.Nodup) :
    (ChenIdx.unitOfVars xs hnodup).varFinset = xs.toFinset := by
  simp [ChenIdx.unitOfVars_def]

private lemma chenDiffDeriv_ofLists_step (t xs : List ℕ+) (ht : t.length = xs.length)
    (hnodup : xs.Nodup) (r : Fin t.length) :
    chenDiffDeriv (xs[r.val]'(ht ▸ r.isLt)).val
        (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)
        (chenFrac (ChenIdx.ofLists t xs ht hnodup)) =
      ((t[r]).val : ℚ) •
        chenFrac (ChenIdx.ofLists (t.set r.val (t[r] + 1)) xs (by simp [ht]) hnodup) := by
  let idx := ChenIdx.ofLists t xs ht hnodup
  have hr_len : r.val < idx.entries.length := by
    simp [idx, ChenIdx.ofLists_entries, ← ht]
  let r' : Fin idx.entries.length := ⟨r.val, hr_len⟩
  have hstep := chenDiffDeriv_chenFrac_step idx r'
  have hfst : (idx.entries[r']).1 = t[r] := by
    simp [idx, r', ChenIdx.ofLists_entries]
  have hsnd : (idx.entries[r']).2 = xs[r.val]'(ht ▸ r.isLt) := by
    simp [idx, r', ChenIdx.ofLists_entries]
  have hprev :
      (if h : 0 < r'.val then (idx.entries[r'.val - 1]).2.val else 0) =
        if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0 := by
    by_cases hr : 0 < r.val
    · simp [hr, idx, r', ChenIdx.ofLists_entries]
    · simp [hr, r']
  rw [hfst, hsnd, hprev, ChenIdx.incExp_ofLists t xs ht hnodup r] at hstep
  exact hstep

private lemma chenDiffDeriv_pow_ofLists_of_eq_one (t xs : List ℕ+) (ht : t.length = xs.length)
    (hnodup : xs.Nodup) (r : Fin t.length) (hr1 : t[r] = 1) (m : ℕ) :
    ((chenDiffDeriv (xs[r.val]'(ht ▸ r.isLt)).val
        (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^ m)
        (chenFrac (ChenIdx.ofLists t xs ht hnodup)) =
      (m.factorial : ℚ) •
        chenFrac
          (ChenIdx.ofLists (t.set r.val m.succPNat) xs (by simp [ht]) hnodup) := by
  induction m with
  | zero =>
    have hset : t.set r.val (0 : ℕ).succPNat = t := by
      have h1 : (0 : ℕ).succPNat = t[r.val] := hr1.symm
      rw [h1]
      exact List.set_getElem_self r.isLt
    rw [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, one_smul]
    congr 1
    ext1
    simp [ChenIdx.ofLists_entries, hset]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
    let t' := t.set r.val n.succPNat
    have ht' : t'.length = xs.length := by simp [t', ht]
    let r' : Fin t'.length := ⟨r.val, by simp [t']⟩
    have hstep := chenDiffDeriv_ofLists_step t' xs ht' hnodup r'
    have hget : t'[r'] = n.succPNat := by
      simp [t', r']
    have hadd : n.succPNat + 1 = (n + 1).succPNat := by
      apply PNat.eq
      simp [Nat.succPNat_coe]
    have hset2 : t'.set r.val (t'[r'] + 1) = t.set r.val (n + 1).succPNat := by
      rw [hget, hadd]
      simp [t']
    have hcoe : (t'[r']).val = n + 1 := by
      rw [hget]
      exact Nat.succPNat_coe n
    have hstep' :
        chenDiffDeriv (xs[r.val]'(ht ▸ r.isLt)).val
            (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)
            (chenFrac (ChenIdx.ofLists t' xs ht' hnodup)) =
          ((n + 1 : ℕ) : ℚ) •
            chenFrac
              (ChenIdx.ofLists (t.set r.val (n + 1).succPNat) xs (by simp [ht]) hnodup) := by
      dsimp only [r'] at hstep hcoe hset2
      rw [hcoe] at hstep
      convert hstep using 3
      ext1
      rw [ChenIdx.ofLists_entries, ChenIdx.ofLists_entries, hset2]
    rw [hstep', smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma set_replicate_succ_append_drop :
    ∀ (s : List ℕ+) (n : ℕ) (hlt : n < s.length),
      (List.replicate (n + 1) 1 ++ s.drop (n + 1)).set n (s[n]'hlt) =
        List.replicate n 1 ++ s.drop n
  | _ :: _, 0, _ => rfl
  | _ :: rest, n + 1, hlt => by
    simp only [List.replicate_succ, List.cons_append, List.set_cons_succ,
      List.drop_succ_cons, List.getElem_cons_succ]
    exact congrArg (1 :: ·)
      (set_replicate_succ_append_drop rest n (Nat.lt_of_succ_lt_succ hlt))

private lemma drop_ofFn_chenDiffDeriv_prod (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) :
    ∀ (d n : ℕ) (_hd : d = s.length - n) (hn : n ≤ s.length),
      (((List.ofFn fun r : Fin s.length ↦
          (chenDiffDeriv (xs[r.val]'(hlen ▸ r.isLt)).val
            (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^
            ((s[r]).val - 1)).drop n).prod)
        (chenFrac (ChenIdx.unitOfVars xs hnodup)) =
      (∏ r : Fin s.length,
          if n ≤ r.val then (((s[r]).val - 1).factorial : ℚ) else 1) •
        chenFrac
          (ChenIdx.ofLists (List.replicate n 1 ++ s.drop n) xs (by simp [hlen]; omega) hnodup) := by
  intro d
  induction d with
  | zero =>
    intro n hd hn
    have hns : n = s.length := by omega
    subst hns
    have hdrop :
        (List.ofFn fun r : Fin s.length ↦
          (chenDiffDeriv (xs[r.val]'(hlen ▸ r.isLt)).val
            (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^
            ((s[r]).val - 1)).drop s.length = [] := by
      simp
    have hprod1 :
        (∏ r : Fin s.length,
          if s.length ≤ r.val then (((s[r]).val - 1).factorial : ℚ) else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt r.isLt)
    rw [hdrop, List.prod_nil, one_apply_eq_self, hprod1, one_smul]
    congr 1
    ext1
    rw [ChenIdx.unitOfVars_entries, ChenIdx.ofLists_entries, List.drop_length, List.append_nil,
      hlen]
  | succ d ih =>
    intro n hd hn
    have hlt : n < s.length := by omega
    have hle_succ : n + 1 ≤ s.length := Nat.succ_le_of_lt hlt
    have hd' : d = s.length - (n + 1) := by omega
    let opFn : Fin s.length → ChenFractionSpace →ₗ[ℚ] ChenFractionSpace := fun r ↦
      (chenDiffDeriv (xs[r.val]'(hlen ▸ r.isLt)).val
        (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^
        ((s[r]).val - 1)
    have hdrop_cons :
        (List.ofFn opFn).drop n = opFn ⟨n, hlt⟩ :: (List.ofFn opFn).drop (n + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp [hlt])]
      simp
    change ((List.ofFn opFn).drop n).prod (chenFrac (ChenIdx.unitOfVars xs hnodup)) = _
    rw [hdrop_cons, List.prod_cons, mul_apply_eq_comp, ih (n + 1) hd' hle_succ, map_smul]
    let t := List.replicate (n + 1) (1 : ℕ+) ++ s.drop (n + 1)
    have ht : t.length = xs.length := by simp [t, hlen]; omega
    have hrn_lt : n < t.length := by rw [ht, ← hlen]; exact hlt
    let rn : Fin t.length := ⟨n, hrn_lt⟩
    have hrn1 : t[rn] = 1 := by
      simp [t, rn]
    have hpow := chenDiffDeriv_pow_ofLists_of_eq_one t xs ht hnodup rn hrn1 ((s[n]).val - 1)
    have hsn : ((s[n]).val - 1).succPNat = s[n] := by
      apply PNat.eq
      have hpos := (s[n]).pos
      rw [Nat.succPNat_coe]
      omega
    have hset_eq : t.set n s[n] = List.replicate n 1 ++ s.drop n :=
      set_replicate_succ_append_drop s n hlt
    have hpow' :
        opFn ⟨n, hlt⟩ (chenFrac (ChenIdx.ofLists t xs ht hnodup)) =
          ((((s[n]).val - 1).factorial : ℕ) : ℚ) •
            chenFrac (ChenIdx.ofLists (List.replicate n 1 ++ s.drop n) xs
              (by simp [hlen]; omega) hnodup) := by
      dsimp only [opFn]
      convert hpow using 2
      ext1
      simp [rn, hsn, hset_eq]
    rw [hpow', smul_smul]
    congr 1
    let r₀ : Fin s.length := ⟨n, hlt⟩
    let f₀ : Fin s.length → ℚ := fun r ↦
      if n ≤ r.val then (((s[r]).val - 1).factorial : ℚ) else 1
    let f₁ : Fin s.length → ℚ := fun r ↦
      if n + 1 ≤ r.val then (((s[r]).val - 1).factorial : ℚ) else 1
    change (∏ r : Fin s.length, f₁ r) * (((s[n]).val - 1).factorial : ℚ) =
      ∏ r : Fin s.length, f₀ r
    rw [← Finset.mul_prod_erase Finset.univ f₁ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ f₀ (Finset.mem_univ r₀)]
    have hsame : (∏ r ∈ Finset.univ.erase r₀, f₁ r) = ∏ r ∈ Finset.univ.erase r₀, f₀ r := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrne : r.val ≠ n := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hr)
      have hiff : n ≤ r.val ↔ n + 1 ≤ r.val := by omega
      dsimp only [f₀, f₁]
      by_cases h1 : n ≤ r.val
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp h1)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 (hiff.mpr h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    rw [hsame]
    have hnot : ¬ n + 1 ≤ r₀.val := by
      dsimp only [r₀]
      omega
    have hf₁ : f₁ r₀ = 1 := ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    have hf₀ : f₀ r₀ = (((s[n]).val - 1).factorial : ℚ) := by
      dsimp only [f₀, r₀]
      exact ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
    rw [hf₁, hf₀, one_mul, mul_comm]

/-- Differential generation of arbitrary Chen fractions from unit-exponent Chen fractions
(Eq. `eq:chenfractionpartial`):
$\binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}} =
\frac{d_{i_1, i_0}^{s_1 - 1} \cdots d_{i_k, i_{k - 1}}^{s_k - 1}}{(s_1 - 1)! \cdots (s_k - 1)!}
\binom{1, \dots, 1}{x_{i_1}, \dots, x_{i_k}}$. -/
theorem chenFrac_eq_prod_chenDiffDeriv_replicate_one (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) :
    chenFrac (ChenIdx.ofLists s xs hlen hnodup) =
      (∏ r : Fin s.length, (((s[r]).val - 1).factorial : ℚ))⁻¹ •
        ((List.ofFn fun r : Fin s.length ↦
            (chenDiffDeriv (xs[r.val]'(hlen ▸ r.isLt)).val
              (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^
              ((s[r]).val - 1)).prod
          (chenFrac (ChenIdx.unitOfVars xs hnodup))) := by
  have h0 := drop_ofFn_chenDiffDeriv_prod s xs hlen hnodup s.length 0 (by omega) (Nat.zero_le _)
  simp only [List.drop_zero, Nat.zero_le, ↓reduceIte, List.replicate_zero, List.nil_append] at h0
  rw [h0, smul_smul, inv_mul_cancel₀, one_smul]
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

end Papers.arxiv_2401_01372
