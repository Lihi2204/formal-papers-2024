module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01441.BryanFulman
public import Papers.arxiv_2403_01441.Defs
public import Papers.arxiv_2403_01441.ExpPolyEngine
public import Papers.arxiv_2403_01441.ExpPolyTables
public import Papers.arxiv_2403_01441.IntExpPoly

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tables of Exceptions and Complete Classification for $1 \le n \le 20$

Zero-exception theorem at $\ell = 0$, pure-`ℕ` subgroup-growth and dynamic-programming evaluators
for $N_\ell(n)$ ($0 \le n \le 31$), exact verification of the exception tables for
$0 \le \ell \le 40$ and $1 \le n \le 30$ together with the $\ell = 2$ range $1 \le n \le 30$, and
the complete classification of exceptions for $1 \le n \le 20$ via compressed `IntExpPoly`
monotone dominance certificates for Abdesselam–Heim–Neuhauser, *On a mod $3$ property of
$\ell$-tuples of pairwise commuting permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal*
2024). Proved under standard Lean axioms.

## Main declarations

- Zero-exception behavior at $\ell = 0$:
  `Papers.arxiv_2403_01441.commutingPermDiscr_zero_left_pos`,
  `Papers.arxiv_2403_01441.not_isException_zero_left`.
- Pure-`ℕ` DP evaluator:
  `Papers.arxiv_2403_01441.gPrimePowNat`, `Papers.arxiv_2403_01441.gNat`,
  `Papers.arxiv_2403_01441.normNatTable`, `Papers.arxiv_2403_01441.normNatTable_spec`,
  `Papers.arxiv_2403_01441.isExcDP`, `Papers.arxiv_2403_01441.isExcDP_iff`.
- Landscape tables and $\ell = 2$ verification:
  `Papers.arxiv_2403_01441.tableExceptionPred`,
  `Papers.arxiv_2403_01441.exceptions_table_one_and_two`,
  `Papers.arxiv_2403_01441.isException_two_right_le_thirty`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_two_left_pos_iff`.
- Discriminant exponential polynomials and complete classification ($1 \le n \le 20$):
  `Papers.arxiv_2403_01441.discrPoly`, `Papers.arxiv_2403_01441.discrPoly_sign_iff`,
  `Papers.arxiv_2403_01441.exception_classification_one_to_twenty`,
  `Papers.arxiv_2403_01441.theorem_klassifikation`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 1.1 (`main.tex:228–309`): Tables 1 and 2 listing
    exceptions for $0 \le \ell \le 20$ and $20 \le \ell \le 40$ across $1 \le n \le 30$.
  - Section 1.2 (`main.tex:356–383`): Theorem 1.4, complete
    classification of exceptions for $1 \le n \le 20$.
  - Section 1.3 (`main.tex:391–406`): $\ell = 2$ log-concavity and exceptions for $1 \le n \le 30$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_01441

/-! ### Zero Exceptions at $\ell = 0$ -/

/-- At $\ell = 0$, the log-concavity discriminant $\Delta_0(n)$ is strictly positive for every
$n \ge 1$, since $\Delta_0(n) = 1 / (n! \, (n + 1)!) > 0$. -/
theorem commutingPermDiscr_zero_left_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < commutingPermDiscr 0 n := by
  rw [commutingPermDiscr_of_one_le _ hn, commutingPermNorm_zero_left, commutingPermNorm_zero_left,
    commutingPermNorm_zero_left]
  have hn0 : n ≠ 0 := by omega
  have hfac_pred : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0).symm
  have hfac_succ : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have hfn : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfp : (0 : ℚ) < ((n - 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  have hfs : (0 : ℚ) < ((n + 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hident :
      (1 / (n.factorial : ℚ)) ^ 2 -
          1 / ((n - 1).factorial : ℚ) * (1 / ((n + 1).factorial : ℚ)) =
        1 / ((n.factorial : ℚ) * ((n + 1).factorial : ℚ)) := by
    have h1 : (n.factorial : ℚ) ≠ 0 := hfn.ne'
    have h2 : ((n - 1).factorial : ℚ) ≠ 0 := hfp.ne'
    have h3 : ((n + 1).factorial : ℚ) ≠ 0 := hfs.ne'
    field_simp [h1, h2, h3]
    rw [hfac_succ, hfac_pred]
    ring
  rw [hident]
  exact one_div_pos.mpr (mul_pos hfn hfs)

/-- At $\ell = 0$, there are no exceptions for any $n \in \mathbb{N}$. -/
theorem not_isException_zero_left (n : ℕ) : ¬ IsException n 0 := by
  rw [isException_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [commutingPermDiscr_def, logConcaveDiscr_zero]; exact lt_irrefl 0
  · exact not_lt_of_gt (commutingPermDiscr_zero_left_pos (Nat.one_le_iff_ne_zero.mpr hn0))

/-! ### Fast Pure-`ℕ` Subgroup-Growth and Dynamic-Programming Evaluator (`n ≤ 31`) -/

/-- Pure-`Init` numerator/denominator accumulator for the Gaussian binomial closed form of
$g_\ell(p^m)$. -/
@[expose] def gPrimePowNumDen (p ℓ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | m + 1 =>
    let prev := gPrimePowNumDen p ℓ m
    (prev.1 * (p ^ (ℓ + m) - 1), prev.2 * (p ^ (m + 1) - 1))

/-- Pure-`Init` exact evaluator for $g_\ell(p^m)$ via integer division of `gPrimePowNumDen`. -/
@[expose] def gPrimePowNat (p m ℓ : ℕ) : ℕ :=
  let nd := gPrimePowNumDen p ℓ m
  nd.1 / nd.2

/-- Definitional unfolding of `gPrimePowNat`. -/
theorem gPrimePowNat_def (p m ℓ : ℕ) :
    gPrimePowNat p m ℓ = (gPrimePowNumDen p ℓ m).1 / (gPrimePowNumDen p ℓ m).2 := rfl

private lemma gPrimePowNumDen_fst (p ℓ m : ℕ) :
    (gPrimePowNumDen p ℓ m).1 = ∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + j - 1) - 1) := by
  induction m with
  | zero => simp [gPrimePowNumDen]
  | succ m ih =>
    rw [gPrimePowNumDen, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m),
      show ℓ + (m + 1) - 1 = ℓ + m by omega]

private lemma gPrimePowNumDen_snd (p ℓ m : ℕ) :
    (gPrimePowNumDen p ℓ m).2 = ∏ j ∈ Finset.Icc 1 m, (p ^ j - 1) := by
  induction m with
  | zero => simp [gPrimePowNumDen]
  | succ m ih =>
    rw [gPrimePowNumDen, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Exact soundness of `gPrimePowNat` against `Group.subgroupGrowth` on prime powers `p ^ m`. -/
theorem gPrimePowNat_eq {p : ℕ} (hp : p.Prime) (m ℓ : ℕ) :
    gPrimePowNat p m ℓ = Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ m) := by
  rw [gPrimePowNat_def, gPrimePowNumDen_fst, gPrimePowNumDen_snd,
    subgroupGrowth_freeAbelian_prime_pow_eq_div hp]

/-- Fast pure-`ℕ` evaluator for $g_\ell(k)$ covering all $1 \le k \le 31$. -/
@[expose] def gNat (ℓ k : ℕ) : ℕ :=
  if ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).contains k then gPrimePowNat k 1 ℓ
  else match k with
    | 1 => 1
    | 4 => gPrimePowNat 2 2 ℓ
    | 6 => gPrimePowNat 2 1 ℓ * gPrimePowNat 3 1 ℓ
    | 8 => gPrimePowNat 2 3 ℓ
    | 9 => gPrimePowNat 3 2 ℓ
    | 10 => gPrimePowNat 2 1 ℓ * gPrimePowNat 5 1 ℓ
    | 12 => gPrimePowNat 2 2 ℓ * gPrimePowNat 3 1 ℓ
    | 14 => gPrimePowNat 2 1 ℓ * gPrimePowNat 7 1 ℓ
    | 15 => gPrimePowNat 3 1 ℓ * gPrimePowNat 5 1 ℓ
    | 16 => gPrimePowNat 2 4 ℓ
    | 18 => gPrimePowNat 2 1 ℓ * gPrimePowNat 3 2 ℓ
    | 20 => gPrimePowNat 2 2 ℓ * gPrimePowNat 5 1 ℓ
    | 21 => gPrimePowNat 3 1 ℓ * gPrimePowNat 7 1 ℓ
    | 22 => gPrimePowNat 2 1 ℓ * gPrimePowNat 11 1 ℓ
    | 24 => gPrimePowNat 2 3 ℓ * gPrimePowNat 3 1 ℓ
    | 25 => gPrimePowNat 5 2 ℓ
    | 26 => gPrimePowNat 2 1 ℓ * gPrimePowNat 13 1 ℓ
    | 27 => gPrimePowNat 3 3 ℓ
    | 28 => gPrimePowNat 2 2 ℓ * gPrimePowNat 7 1 ℓ
    | 30 => gPrimePowNat 2 1 ℓ * gPrimePowNat 3 1 ℓ * gPrimePowNat 5 1 ℓ
    | _ => 0

private lemma gNat_ppow {p m k ℓ : ℕ} (hp : p.Prime) (hk : p ^ m = k) :
    gPrimePowNat p m ℓ = Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k := by
  subst hk; exact gPrimePowNat_eq hp m ℓ

private lemma gNat_mul2 {p₁ m₁ p₂ m₂ k ℓ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hcop : (p₁ ^ m₁).Coprime (p₂ ^ m₂)) (hk : p₁ ^ m₁ * p₂ ^ m₂ = k) :
    gPrimePowNat p₁ m₁ ℓ * gPrimePowNat p₂ m₂ ℓ =
      Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k := by
  subst hk
  rw [gPrimePowNat_eq hp₁ m₁ ℓ, gPrimePowNat_eq hp₂ m₂ ℓ,
    Group.subgroupGrowth_freeAbelian_mul_of_coprime ℓ hcop]

private lemma gNat_mul3 {p₁ p₂ p₃ k ℓ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hcop12 : p₁.Coprime p₂) (hcop123 : (p₁ * p₂).Coprime p₃) (hk : p₁ * p₂ * p₃ = k) :
    gPrimePowNat p₁ 1 ℓ * gPrimePowNat p₂ 1 ℓ * gPrimePowNat p₃ 1 ℓ =
      Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k := by
  subst hk
  rw [gPrimePowNat_eq hp₁ 1 ℓ, gPrimePowNat_eq hp₂ 1 ℓ, gPrimePowNat_eq hp₃ 1 ℓ,
    pow_one, pow_one, pow_one,
    Group.subgroupGrowth_freeAbelian_mul_of_coprime ℓ hcop123,
    Group.subgroupGrowth_freeAbelian_mul_of_coprime ℓ hcop12]

/-- Exact soundness of `gNat ℓ k` against `Group.subgroupGrowth` for all `1 ≤ k ≤ 31`. -/
theorem gNat_eq {ℓ k : ℕ} (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    gNat ℓ k = Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k := by
  interval_cases k
  · simp [gNat, Group.subgroupGrowth_one]
  all_goals dsimp only [gNat, List.contains, List.elem, BEq.beq, Nat.beq]
  all_goals first
    | exact gNat_ppow (by decide) rfl
    | exact gNat_mul2 (by decide) (by decide) (by decide) rfl
    | exact gNat_mul3 (by decide) (by decide) (by decide) (by decide) (by decide) rfl

/-- Pure-`Init` inner product of two `List ℕ` vectors. -/
@[expose] def dotNat : List ℕ → List ℕ → ℕ
  | [], _ | _, [] => 0
  | a :: as, b :: bs => a * b + dotNat as bs

/-- Reverse-ordered dynamic-programming step computing `[N_ℓ(n), ..., N_ℓ(0)]` from a precomputed
list `gs = [g_ℓ(1), ..., g_ℓ(n)]`. -/
@[expose] def normNatTableAux (gs : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | r + 1 =>
    let prev := normNatTableAux gs r
    (dotNat prev gs / (r + 1)) :: prev

/-- Reverse-ordered dynamic-programming table `[N_ℓ(n), ..., N_ℓ(0)]` computing
`commutingPermNormNat ℓ k` for `0 ≤ k ≤ n` (`n ≤ 31`, `1 ≤ ℓ`). -/
@[expose] def normNatTable (ℓ n : ℕ) : List ℕ :=
  normNatTableAux ((List.range n).map fun j ↦ gNat ℓ (j + 1)) n

/-- Definitional unfolding of `normNatTable`. -/
theorem normNatTable_def (ℓ n : ℕ) :
    normNatTable ℓ n = normNatTableAux ((List.range n).map fun j ↦ gNat ℓ (j + 1)) n := rfl

private lemma dotNat_eq_sum (L gs : List ℕ) :
    dotNat L gs = ∑ j ∈ Finset.range (min L.length gs.length), L.getD j 0 * gs.getD j 0 := by
  induction L generalizing gs with
  | nil => cases gs <;> simp [dotNat]
  | cons a L' ih =>
    cases gs with
    | nil => simp [dotNat]
    | cons b gs' =>
      rw [dotNat, ih gs', List.length_cons, List.length_cons, Nat.succ_min_succ,
        Finset.sum_range_succ']
      simp [add_comm]

private lemma normNatTableAux_spec (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hmn : m ≤ n) (hn31 : n ≤ 31) :
    (normNatTableAux ((List.range n).map fun j ↦ gNat ℓ (j + 1)) m).length = m + 1 ∧
      ∀ i ≤ m,
        (normNatTableAux ((List.range n).map fun j ↦ gNat ℓ (j + 1)) m).getD i 0 =
          commutingPermNormNat ℓ (m - i) := by
  set gs : List ℕ := (List.range n).map fun j ↦ gNat ℓ (j + 1)
  have hgs_len : gs.length = n := by simp [gs]
  have hgs_getD : ∀ j < n, gs.getD j 0 = gNat ℓ (j + 1) := by
    intro j hj
    have hj' : j < gs.length := by rw [hgs_len]; exact hj
    rw [List.getD_eq_getElem _ _ hj']
    simp [gs]
  induction m with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [normNatTableAux]
  | succ r ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    refine ⟨by simp [normNatTableAux, hlen], fun i hi ↦ ?_⟩
    cases i with
    | succ j =>
      simp only [normNatTableAux, List.getD_cons_succ, Nat.succ_sub_succ]
      exact hget j (by omega)
    | zero =>
      simp only [normNatTableAux, List.getD_cons_zero, Nat.sub_zero]
      rw [dotNat_eq_sum, hlen, hgs_len, Nat.min_eq_left hmn]
      have hsum :
          (∑ j ∈ Finset.range (r + 1),
              (normNatTableAux gs r).getD j 0 * gs.getD j 0) =
            ∑ k ∈ Finset.Icc 1 (r + 1),
              Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k *
                commutingPermNormNat ℓ (r + 1 - k) := by
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩) fun j hj ↦ ?_
        have hjr : j ≤ r := by rw [Finset.mem_range] at hj; omega
        rw [hget j hjr, hgs_getD j (by omega), gNat_eq (by omega) (by omega),
          Nat.succ_sub_succ_eq_sub, mul_comm]
      rw [hsum, ← mul_commutingPermNormNat_eq_sum hℓ (r + 1),
        Nat.mul_div_right _ (Nat.succ_pos r)]

/-- Full specification of `normNatTable ℓ n`: length `n + 1` and reversed exact values
`commutingPermNormNat ℓ (n - i)` for `1 ≤ ℓ`, `n ≤ 31`, and `i ≤ n`. -/
theorem normNatTable_spec {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn31 : n ≤ 31) :
    (normNatTable ℓ n).length = n + 1 ∧
      ∀ i ≤ n, (normNatTable ℓ n).getD i 0 = commutingPermNormNat ℓ (n - i) :=
  normNatTableAux_spec ℓ n n hℓ le_rfl hn31

/-- Decidable strict log-convexity check `N_ℓ(n)^2 < N_ℓ(n - 1) * N_ℓ(n + 1)` reading from a
reversed DP table `tbl = normNatTable ℓ maxN`. -/
@[expose] def isExcDP (ℓ n : ℕ) (tbl : List ℕ) : Bool :=
  let maxN := tbl.length - 1
  let a := tbl.getD (maxN - n) 0
  let b := tbl.getD (maxN - (n - 1)) 0
  let c := tbl.getD (maxN - (n + 1)) 0
  decide (1 ≤ ℓ) && decide (1 ≤ n) && decide (a * a < b * c)

/-- Definitional unfolding of `isExcDP`. -/
theorem isExcDP_def (ℓ n : ℕ) (tbl : List ℕ) :
    isExcDP ℓ n tbl =
      (let maxN := tbl.length - 1
       let a := tbl.getD (maxN - n) 0
       let b := tbl.getD (maxN - (n - 1)) 0
       let c := tbl.getD (maxN - (n + 1)) 0
       decide (1 ≤ ℓ) && decide (1 ≤ n) && decide (a * a < b * c)) := rfl

/-- Soundness and completeness of `isExcDP ℓ n (normNatTable ℓ maxN)` against `IsException n ℓ`. -/
theorem isExcDP_iff {ℓ n maxN : ℕ} (hℓ : 1 ≤ ℓ) (hn1 : 1 ≤ n) (hmax : n + 1 ≤ maxN)
    (hmax31 : maxN ≤ 31) :
    isExcDP ℓ n (normNatTable ℓ maxN) = true ↔ IsException n ℓ := by
  obtain ⟨hlen, hget⟩ := normNatTable_spec hℓ hmax31
  rw [isExcDP_def]
  simp only [hlen, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq]
  rw [hget (maxN - n) (by omega), hget (maxN - (n - 1)) (by omega),
    hget (maxN - (n + 1)) (by omega),
    show maxN - (maxN - n) = n by omega,
    show maxN - (maxN - (n - 1)) = n - 1 by omega,
    show maxN - (maxN - (n + 1)) = n + 1 by omega,
    isException_def, commutingPermDiscr_of_one_le _ hn1,
    ← ratCast_commutingPermNormNat hℓ n, ← ratCast_commutingPermNormNat hℓ (n - 1),
    ← ratCast_commutingPermNormNat hℓ (n + 1)]
  constructor
  · intro ⟨_, hlt⟩
    have hltQ : ((commutingPermNormNat ℓ n * commutingPermNormNat ℓ n : ℕ) : ℚ) <
        ((commutingPermNormNat ℓ (n - 1) * commutingPermNormNat ℓ (n + 1) : ℕ) : ℚ) :=
      Nat.cast_lt.mpr hlt
    push_cast at hltQ
    nlinarith
  · intro hneg
    refine ⟨⟨hℓ, hn1⟩, ?_⟩
    have hltQ : ((commutingPermNormNat ℓ n * commutingPermNormNat ℓ n : ℕ) : ℚ) <
        ((commutingPermNormNat ℓ (n - 1) * commutingPermNormNat ℓ (n + 1) : ℕ) : ℚ) := by
      push_cast; nlinarith
    exact Nat.cast_lt.mp hltQ

/-! ### Verification of Tables 1 & 2 (`0 ≤ ℓ ≤ 40`, `1 ≤ n ≤ 30`) and $\ell = 2$ -/

/-- Explicit piecewise exception predicate for $1 \le n \le 30$ and $0 \le \ell \le 40$
(`main.tex:231–309`). -/
def tableExceptionPred (n ℓ : ℕ) : Prop :=
  match n with
  | 1 => 2 ≤ ℓ
  | 3 => 2 ≤ ℓ ∧ ℓ ≤ 13
  | 4 => 16 ≤ ℓ
  | 5 => 2 ≤ ℓ ∧ ℓ ≤ 19
  | 7 => 2 ≤ ℓ
  | 8 => 15 ≤ ℓ ∧ ℓ ≤ 26
  | 9 => 2 ≤ ℓ ∧ ℓ ≤ 12
  | 10 => 22 ≤ ℓ
  | 11 => 2 ≤ ℓ ∧ ℓ ≤ 35
  | 13 => (2 ≤ ℓ ∧ ℓ ≤ 9) ∨ 26 ≤ ℓ
  | 14 => 20 ≤ ℓ
  | 15 => 2 ≤ ℓ ∧ ℓ ≤ 8
  | 16 => 29 ≤ ℓ
  | 17 => (2 ≤ ℓ ∧ ℓ ≤ 6) ∨ 24 ≤ ℓ
  | 19 => (2 ≤ ℓ ∧ ℓ ≤ 4) ∨ 32 ≤ ℓ
  | 20 => 27 ≤ ℓ
  | 21 => 2 ≤ ℓ ∧ ℓ ≤ 3
  | 22 => 34 ≤ ℓ
  | 23 => ℓ = 2 ∨ 29 ≤ ℓ
  | 25 => ℓ = 2 ∨ 36 ≤ ℓ
  | 26 => 32 ≤ ℓ
  | 28 => 38 ≤ ℓ
  | 29 => 33 ≤ ℓ
  | _ => False

/-- Definitional unfolding of `tableExceptionPred`. -/
theorem tableExceptionPred_def (n ℓ : ℕ) :
    tableExceptionPred n ℓ = match n with
      | 1 => 2 ≤ ℓ | 3 => 2 ≤ ℓ ∧ ℓ ≤ 13 | 4 => 16 ≤ ℓ | 5 => 2 ≤ ℓ ∧ ℓ ≤ 19
      | 7 => 2 ≤ ℓ | 8 => 15 ≤ ℓ ∧ ℓ ≤ 26 | 9 => 2 ≤ ℓ ∧ ℓ ≤ 12 | 10 => 22 ≤ ℓ
      | 11 => 2 ≤ ℓ ∧ ℓ ≤ 35 | 13 => (2 ≤ ℓ ∧ ℓ ≤ 9) ∨ 26 ≤ ℓ | 14 => 20 ≤ ℓ
      | 15 => 2 ≤ ℓ ∧ ℓ ≤ 8 | 16 => 29 ≤ ℓ | 17 => (2 ≤ ℓ ∧ ℓ ≤ 6) ∨ 24 ≤ ℓ
      | 19 => (2 ≤ ℓ ∧ ℓ ≤ 4) ∨ 32 ≤ ℓ | 20 => 27 ≤ ℓ | 21 => 2 ≤ ℓ ∧ ℓ ≤ 3
      | 22 => 34 ≤ ℓ | 23 => ℓ = 2 ∨ 29 ≤ ℓ | 25 => ℓ = 2 ∨ 36 ≤ ℓ
      | 26 => 32 ≤ ℓ | 28 => 38 ≤ ℓ | 29 => 33 ≤ ℓ | _ => False := by
  rfl

private def tableExceptionBool (n ℓ : ℕ) : Bool :=
  match n with
  | 1 => decide (2 ≤ ℓ)
  | 3 => decide (2 ≤ ℓ ∧ ℓ ≤ 13)
  | 4 => decide (16 ≤ ℓ)
  | 5 => decide (2 ≤ ℓ ∧ ℓ ≤ 19)
  | 7 => decide (2 ≤ ℓ)
  | 8 => decide (15 ≤ ℓ ∧ ℓ ≤ 26)
  | 9 => decide (2 ≤ ℓ ∧ ℓ ≤ 12)
  | 10 => decide (22 ≤ ℓ)
  | 11 => decide (2 ≤ ℓ ∧ ℓ ≤ 35)
  | 13 => decide ((2 ≤ ℓ ∧ ℓ ≤ 9) ∨ 26 ≤ ℓ)
  | 14 => decide (20 ≤ ℓ)
  | 15 => decide (2 ≤ ℓ ∧ ℓ ≤ 8)
  | 16 => decide (29 ≤ ℓ)
  | 17 => decide ((2 ≤ ℓ ∧ ℓ ≤ 6) ∨ 24 ≤ ℓ)
  | 19 => decide ((2 ≤ ℓ ∧ ℓ ≤ 4) ∨ 32 ≤ ℓ)
  | 20 => decide (27 ≤ ℓ)
  | 21 => decide (2 ≤ ℓ ∧ ℓ ≤ 3)
  | 22 => decide (34 ≤ ℓ)
  | 23 => decide (ℓ = 2 ∨ 29 ≤ ℓ)
  | 25 => decide (ℓ = 2 ∨ 36 ≤ ℓ)
  | 26 => decide (32 ≤ ℓ)
  | 28 => decide (38 ≤ ℓ)
  | 29 => decide (33 ≤ ℓ)
  | _ => false

private lemma tableExceptionBool_eq_true_iff {n : ℕ} (hn30 : n ≤ 30) (ℓ : ℕ) :
    tableExceptionBool n ℓ = true ↔ tableExceptionPred n ℓ := by
  rw [tableExceptionPred_def]
  interval_cases n <;> simp [tableExceptionBool]

private def checkTable12 : Bool :=
  (List.range 40).all fun i ↦
    let ℓ := i + 1
    let tbl := normNatTable ℓ 31
    (List.range 30).all fun j ↦
      isExcDP ℓ (j + 1) tbl == tableExceptionBool (j + 1) ℓ

private lemma checkTable12_eq_true : checkTable12 = true := by decide

/-- Complete equivalence `IsException n ℓ ↔ tableExceptionPred n ℓ` across all
$1 \le n \le 30$ and $0 \le \ell \le 40$ (`main.tex:231–309`). -/
theorem exceptions_table_one_and_two {n ℓ : ℕ} (hn1 : 1 ≤ n) (hn30 : n ≤ 30) (hℓ : ℓ ≤ 40) :
    IsException n ℓ ↔ tableExceptionPred n ℓ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · refine ⟨fun h ↦ absurd h (not_isException_zero_left n), fun h ↦ ?_⟩
    exfalso; rw [tableExceptionPred_def] at h
    interval_cases n <;> simp at h
  · have hcheck := checkTable12_eq_true
    rw [checkTable12, List.all_eq_true] at hcheck
    have hrow := hcheck (ℓ - 1) (List.mem_range.mpr (by omega))
    rw [show ℓ - 1 + 1 = ℓ by omega, List.all_eq_true] at hrow
    have hcell := hrow (n - 1) (List.mem_range.mpr (by omega))
    rw [show n - 1 + 1 = n by omega, beq_iff_eq] at hcell
    rw [← isExcDP_iff (by omega) hn1 (by omega) (by decide : 31 ≤ 31), hcell,
      tableExceptionBool_eq_true_iff hn30]

/-- At $\ell = 2$ (where $N_2(n) = p(n)$), the exceptions in $1 \le n \le 30$ are precisely the
odd integers $n \le 25$. -/
theorem isException_two_right_le_thirty {n : ℕ} (hn1 : 1 ≤ n) (hn30 : n ≤ 30) :
    IsException n 2 ↔ Odd n ∧ n ≤ 25 := by
  rw [exceptions_table_one_and_two hn1 hn30 (by decide : 2 ≤ 40), tableExceptionPred_def]
  interval_cases n <;> simp [Nat.odd_iff]

private def checkTwoPos : Bool :=
  let tbl := normNatTable 2 31
  (List.range 30).all fun j ↦
    let n := j + 1
    let a := tbl.getD (31 - n) 0
    let b := tbl.getD (31 - (n - 1)) 0
    let c := tbl.getD (31 - (n + 1)) 0
    decide (b * c < a * a) == (decide (n % 2 = 0) || decide (27 ≤ n))

private lemma checkTwoPos_eq_true : checkTwoPos = true := by decide

/-- At $\ell = 2$ (where $N_2(n) = p(n)$), $\Delta_2(n) > 0$ for $1 \le n \le 30$ if and only if
$n$ is even or $n \ge 27$ (`main.tex:393, 406`). -/
theorem commutingPermDiscr_two_left_pos_iff {n : ℕ} (hn1 : 1 ≤ n) (hn30 : n ≤ 30) :
    0 < commutingPermDiscr 2 n ↔ Even n ∨ 27 ≤ n := by
  have hcheck := checkTwoPos_eq_true
  rw [checkTwoPos, List.all_eq_true] at hcheck
  have hcell := hcheck (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega, beq_iff_eq] at hcell
  obtain ⟨_, hget⟩ := normNatTable_spec (by decide : 1 ≤ 2) (by decide : 31 ≤ 31)
  rw [hget (31 - n) (by omega), hget (31 - (n - 1)) (by omega), hget (31 - (n + 1)) (by omega),
    show 31 - (31 - n) = n by omega, show 31 - (31 - (n - 1)) = n - 1 by omega,
    show 31 - (31 - (n + 1)) = n + 1 by omega] at hcell
  have hpos_iff :
      0 < commutingPermDiscr 2 n ↔
        commutingPermNormNat 2 (n - 1) * commutingPermNormNat 2 (n + 1) <
          commutingPermNormNat 2 n * commutingPermNormNat 2 n := by
    rw [commutingPermDiscr_of_one_le _ hn1,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 2) n,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 2) (n - 1),
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 2) (n + 1)]
    constructor
    · intro hpos
      have hQ : ((commutingPermNormNat 2 (n - 1) * commutingPermNormNat 2 (n + 1) : ℕ) : ℚ) <
          ((commutingPermNormNat 2 n * commutingPermNormNat 2 n : ℕ) : ℚ) := by
        push_cast; nlinarith
      exact Nat.cast_lt.mp hQ
    · intro hlt
      have hQ : ((commutingPermNormNat 2 (n - 1) * commutingPermNormNat 2 (n + 1) : ℕ) : ℚ) <
          ((commutingPermNormNat 2 n * commutingPermNormNat 2 n : ℕ) : ℚ) := Nat.cast_lt.mpr hlt
      push_cast at hQ; nlinarith
  have hdec :
      (commutingPermNormNat 2 (n - 1) * commutingPermNormNat 2 (n + 1) <
          commutingPermNormNat 2 n * commutingPermNormNat 2 n) ↔
        decide (commutingPermNormNat 2 (n - 1) * commutingPermNormNat 2 (n + 1) <
          commutingPermNormNat 2 n * commutingPermNormNat 2 n) = true := by
    simp only [decide_eq_true_eq]
  rw [hpos_iff, hdec, hcell, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, Nat.even_iff]

/-! ### Discriminant Exponential Polynomials and Compressed Tail Certificates (`1 ≤ n ≤ 20`) -/

/-- Computes the clear-denominator discriminant exponential polynomial at index `n` from a
precomputed reverse table `rev = nScaledPolyRev 21`, using linear-time `IntExpPoly.merge`. -/
@[expose] def discrPolyFrom (rev : List IntExpPoly) (n : ℕ) : IntExpPoly :=
  let pN := rev.getD (21 - n) []
  let pPrev := rev.getD (21 - (n - 1)) []
  let pNext := rev.getD (21 - (n + 1)) []
  IntExpPoly.merge
    (IntExpPoly.scale ((n + 1 : ℕ) : ℤ) (IntExpPoly.mulDesc pN pN))
    (IntExpPoly.scale (-(n : ℤ)) (IntExpPoly.mulDesc pPrev pNext))

/-- Pure-`ℤ` exponential polynomial representing
$(n + 1) \, (5040^n n!)^2 \, \Delta_\ell(n)$ for $1 \le n \le 20$ and $1 \le \ell$. -/
@[expose] def discrPoly (n : ℕ) : IntExpPoly :=
  discrPolyFrom (nScaledPolyRev 21) n

/-- Definitional unfolding of `discrPoly`. -/
theorem discrPoly_def (n : ℕ) : discrPoly n = discrPolyFrom (nScaledPolyRev 21) n := rfl

private lemma nPolyScale_discr_balance {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * nPolyScale n ^ 2 = n * nPolyScale (n - 1) * nPolyScale (n + 1) := by
  have hn0 : n ≠ 0 := by omega
  simp only [nPolyScale_def]
  have hpow : (5040 ^ n) ^ 2 = 5040 ^ (n - 1) * 5040 ^ (n + 1) := by
    rw [sq, ← pow_add, ← pow_add, show n + n = n - 1 + (n + 1) by omega]
  have hfac1 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred hn0
  have hfac2 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  calc (n + 1) * (5040 ^ n * n.factorial) ^ 2
      = (5040 ^ n) ^ 2 * (n.factorial * ((n + 1) * n.factorial)) := by ring
    _ = (5040 ^ (n - 1) * 5040 ^ (n + 1)) * (n * (n - 1).factorial * (n + 1).factorial) := by
        rw [hpow, hfac1, hfac2]
    _ = n * (5040 ^ (n - 1) * (n - 1).factorial) * (5040 ^ (n + 1) * (n + 1).factorial) := by
        ring

/-- Exact evaluation identity linking `discrPoly n` to `commutingPermDiscr ℓ n`. -/
theorem discrPoly_eval {n ℓ : ℕ} (hn1 : 1 ≤ n) (hn20 : n ≤ 20) (hℓ : 1 ≤ ℓ) :
    ((discrPoly n).eval ℓ : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (nPolyScale n : ℚ) ^ 2 * commutingPermDiscr ℓ n := by
  have hN : (((nScaledPolyRev 21).getD (21 - n) []).eval ℓ : ℚ) =
      (nPolyScale n : ℚ) * commutingPermNorm ℓ n := by
    rw [nScaledPolyRev_getD_eq 21 (21 - n) (by omega), show 21 - (21 - n) = n by omega]
    exact nScaledPoly_eval (by omega) hℓ
  have hPrev : (((nScaledPolyRev 21).getD (21 - (n - 1)) []).eval ℓ : ℚ) =
      (nPolyScale (n - 1) : ℚ) * commutingPermNorm ℓ (n - 1) := by
    rw [nScaledPolyRev_getD_eq 21 (21 - (n - 1)) (by omega),
      show 21 - (21 - (n - 1)) = n - 1 by omega]
    exact nScaledPoly_eval (by omega) hℓ
  have hNext : (((nScaledPolyRev 21).getD (21 - (n + 1)) []).eval ℓ : ℚ) =
      (nPolyScale (n + 1) : ℚ) * commutingPermNorm ℓ (n + 1) := by
    rw [nScaledPolyRev_getD_eq 21 (21 - (n + 1)) (by omega),
      show 21 - (21 - (n + 1)) = n + 1 by omega]
    exact nScaledPoly_eval (by omega) hℓ
  have hbal : ((n + 1 : ℕ) : ℚ) * (nPolyScale n : ℚ) ^ 2 =
      (n : ℚ) * (nPolyScale (n - 1) : ℚ) * (nPolyScale (n + 1) : ℚ) := by
    exact_mod_cast nPolyScale_discr_balance hn1
  rw [discrPoly_def, discrPolyFrom, IntExpPoly.eval_merge, IntExpPoly.eval_scale,
    IntExpPoly.eval_scale, IntExpPoly.eval_mulDesc, IntExpPoly.eval_mulDesc,
    Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_neg, Int.cast_natCast,
    hN, hPrev, hNext, commutingPermDiscr_of_one_le _ hn1]
  linear_combination commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1) * hbal

/-- Exact sign equivalence between `(discrPoly n).eval ℓ` and `commutingPermDiscr ℓ n` for
$1 \le n \le 20$ and $1 \le \ell$. -/
theorem discrPoly_sign_iff {n ℓ : ℕ} (hn1 : 1 ≤ n) (hn20 : n ≤ 20) (hℓ : 1 ≤ ℓ) :
    (0 < (discrPoly n).eval ℓ ↔ 0 < commutingPermDiscr ℓ n) ∧
      ((discrPoly n).eval ℓ < 0 ↔ IsException n ℓ) := by
  have hev := discrPoly_eval hn1 hn20 hℓ
  have hsc : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) * (nPolyScale n : ℚ) ^ 2 :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
      (sq_pos_of_pos (Nat.cast_pos.mpr (nPolyScale_pos n)))
  constructor
  · constructor
    · intro h
      have hQ : (0 : ℚ) < ((discrPoly n).eval ℓ : ℚ) := by exact_mod_cast h
      rw [hev] at hQ
      exact (mul_pos_iff_of_pos_left hsc).mp hQ
    · intro h
      have hQ : (0 : ℚ) < ((discrPoly n).eval ℓ : ℚ) := by rw [hev]; exact mul_pos hsc h
      exact_mod_cast hQ
  · rw [isException_def]
    constructor
    · intro h
      have hQ : ((discrPoly n).eval ℓ : ℚ) < 0 := by exact_mod_cast h
      rw [hev] at hQ
      exact (mul_neg_iff.mp hQ).elim (fun ⟨_, h2⟩ ↦ h2)
        (fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr hsc.le))
    · intro h
      have hQ : ((discrPoly n).eval ℓ : ℚ) < 0 := by rw [hev]; exact mul_neg_of_pos_of_neg hsc h
      exact_mod_cast hQ

private lemma nScaledPoly_eval_nonneg {m ℓ : ℕ} (hm : m ≤ 21) (hℓ : 1 ≤ ℓ) :
    0 ≤ (nScaledPoly m).eval ℓ := by
  have hQ : (0 : ℚ) < ((nScaledPoly m).eval ℓ : ℚ) := by
    rw [nScaledPoly_eval hm hℓ]
    exact mul_pos (Nat.cast_pos.mpr (nPolyScale_pos m)) (commutingPermNorm_pos ℓ m)
  exact le_of_lt (by exact_mod_cast hQ)

private def tailSpec (n : ℕ) : ℕ × Bool :=
  match n with
  | 4 => (16, false)
  | 5 => (21, true)
  | 6 => (17, true)
  | 7 => (22, false)
  | 8 => (30, true)
  | 9 => (20, true)
  | 10 => (25, false)
  | 11 => (37, true)
  | 12 => (20, true)
  | 13 => (27, false)
  | 14 => (45, true)
  | 15 => (24, true)
  | 16 => (30, false)
  | 17 => (55, true)
  | 18 => (31, true)
  | 19 => (35, false)
  | 20 => (36, false)
  | _ => (1, true)

private def checkTailCompressed (rev : List (IntExpPoly × IntExpPoly)) (n L₀ : ℕ)
    (wantPos : Bool) : Bool :=
  let pN := rev.getD (21 - n) ([], [])
  let pPrev := rev.getD (21 - (n - 1)) ([], [])
  let pNext := rev.getD (21 - (n + 1)) ([], [])
  if wantPos then
    let aLo := IntExpPoly.compressLo 8 pN.1
    let bHi := IntExpPoly.compressHi 8 pPrev.2
    let cHi := IntExpPoly.compressHi 8 pNext.2
    let Q := IntExpPoly.merge
      (IntExpPoly.scale ((n + 1 : ℕ) : ℤ) (IntExpPoly.mulDesc aLo aLo))
      (IntExpPoly.scale (-(n : ℤ)) (IntExpPoly.mulDesc bHi cHi))
    aLo.dominatesFrom L₀ && Q.dominatesFrom L₀
  else
    let aHi := IntExpPoly.compressHi 8 pN.2
    let bLo := IntExpPoly.compressLo 8 pPrev.1
    let cLo := IntExpPoly.compressLo 8 pNext.1
    let Q := IntExpPoly.merge
      (IntExpPoly.scale (n : ℤ) (IntExpPoly.mulDesc bLo cLo))
      (IntExpPoly.scale (-((n + 1 : ℕ) : ℤ)) (IntExpPoly.mulDesc aHi aHi))
    bLo.dominatesFrom L₀ && cLo.dominatesFrom L₀ && Q.dominatesFrom L₀

private def checkAllTails : Bool :=
  let rev := boundTable21
  (List.range 17).all fun j ↦
    let n := j + 4
    let spec := tailSpec n
    checkTailCompressed rev n spec.1 spec.2

private lemma checkAllTails_eq_true : checkAllTails = true := by decide

private lemma nScaledBound_sand {m ℓ : ℕ} (hm : m ≤ 21) (hℓ : 1 ≤ ℓ) :
    (nScaledBoundLo m).eval ℓ ≤ (nScaledPoly m).eval ℓ ∧
      (nScaledPoly m).eval ℓ ≤ (nScaledBoundHi m).eval ℓ := by
  have hb := nScaledBound_eval hm hℓ
  rw [← nScaledPoly_eval hm hℓ] at hb
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

private lemma tail_cert_sound {n ℓ : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20)
    (hℓ : (tailSpec n).1 ≤ ℓ) :
    if (tailSpec n).2 then ¬ IsException n ℓ else IsException n ℓ := by
  have hcheck := checkAllTails_eq_true
  rw [checkAllTails, List.all_eq_true] at hcheck
  have hdom := hcheck (n - 4) (List.mem_range.mpr (by omega))
  rw [show n - 4 + 4 = n by omega, ← nScaledBoundRev_21_eq] at hdom
  have hℓ1 : 1 ≤ ℓ := by
    have : 1 ≤ (tailSpec n).1 := by interval_cases n <;> decide
    omega
  have hpN : (nScaledPolyRev 21).getD (21 - n) [] = nScaledPoly n := by
    rw [nScaledPolyRev_getD_eq 21 (21 - n) (by omega), show 21 - (21 - n) = n by omega]
  have hpPrev : (nScaledPolyRev 21).getD (21 - (n - 1)) [] = nScaledPoly (n - 1) := by
    rw [nScaledPolyRev_getD_eq 21 (21 - (n - 1)) (by omega),
      show 21 - (21 - (n - 1)) = n - 1 by omega]
  have hpNext : (nScaledPolyRev 21).getD (21 - (n + 1)) [] = nScaledPoly (n + 1) := by
    rw [nScaledPolyRev_getD_eq 21 (21 - (n + 1)) (by omega),
      show 21 - (21 - (n + 1)) = n + 1 by omega]
  have hbN : (nScaledBoundRev 21).getD (21 - n) ([], []) =
      (nScaledBoundLo n, nScaledBoundHi n) := by
    rw [nScaledBoundRev_getD_eq 21 (21 - n) (by omega), show 21 - (21 - n) = n by omega]
  have hbPrev : (nScaledBoundRev 21).getD (21 - (n - 1)) ([], []) =
      (nScaledBoundLo (n - 1), nScaledBoundHi (n - 1)) := by
    rw [nScaledBoundRev_getD_eq 21 (21 - (n - 1)) (by omega),
      show 21 - (21 - (n - 1)) = n - 1 by omega]
  have hbNext : (nScaledBoundRev 21).getD (21 - (n + 1)) ([], []) =
      (nScaledBoundLo (n + 1), nScaledBoundHi (n + 1)) := by
    rw [nScaledBoundRev_getD_eq 21 (21 - (n + 1)) (by omega),
      show 21 - (21 - (n + 1)) = n + 1 by omega]
  have hD_eval : (discrPoly n).eval ℓ =
      ((n + 1 : ℕ) : ℤ) * ((nScaledPoly n).eval ℓ * (nScaledPoly n).eval ℓ) -
        (n : ℤ) * ((nScaledPoly (n - 1)).eval ℓ * (nScaledPoly (n + 1)).eval ℓ) := by
    rw [discrPoly_def, discrPolyFrom, hpN, hpPrev, hpNext, IntExpPoly.eval_merge,
      IntExpPoly.eval_scale, IntExpPoly.eval_scale, IntExpPoly.eval_mulDesc,
      IntExpPoly.eval_mulDesc]; ring
  have hN0 : 0 ≤ (nScaledPoly n).eval ℓ := nScaledPoly_eval_nonneg (by omega) hℓ1
  have hP0 : 0 ≤ (nScaledPoly (n - 1)).eval ℓ := nScaledPoly_eval_nonneg (by omega) hℓ1
  have hX0 : 0 ≤ (nScaledPoly (n + 1)).eval ℓ := nScaledPoly_eval_nonneg (by omega) hℓ1
  have hsN := nScaledBound_sand (by omega : n ≤ 21) hℓ1
  have hsPrev := nScaledBound_sand (by omega : n - 1 ≤ 21) hℓ1
  have hsNext := nScaledBound_sand (by omega : n + 1 ≤ 21) hℓ1
  have hsign := discrPoly_sign_iff (by omega) hn20 hℓ1
  rw [checkTailCompressed, hbN, hbPrev, hbNext] at hdom
  cases hb : (tailSpec n).2 with
  | true =>
    simp only [hb, ite_true, Bool.and_eq_true] at hdom ⊢
    have haPos := IntExpPoly.eval_pos_of_dominatesFrom hdom.1 hℓ
    have hQPos := IntExpPoly.eval_pos_of_dominatesFrom hdom.2 hℓ
    have haLe := (IntExpPoly.eval_compressLo_le 8 (pairwise_nScaledBound n).1 ℓ).trans hsN.1
    have hbLe :=
      hsPrev.2.trans (IntExpPoly.le_eval_compressHi 8 (pairwise_nScaledBound (n - 1)).2 ℓ)
    have hcLe :=
      hsNext.2.trans (IntExpPoly.le_eval_compressHi 8 (pairwise_nScaledBound (n + 1)).2 ℓ)
    rw [IntExpPoly.eval_merge, IntExpPoly.eval_scale, IntExpPoly.eval_scale,
      IntExpPoly.eval_mulDesc, IntExpPoly.eval_mulDesc] at hQPos
    have hsq : (IntExpPoly.compressLo 8 (nScaledBoundLo n)).eval ℓ *
        (IntExpPoly.compressLo 8 (nScaledBoundLo n)).eval ℓ ≤
        (nScaledPoly n).eval ℓ * (nScaledPoly n).eval ℓ :=
      mul_le_mul haLe haLe haPos.le hN0
    have hprod : (nScaledPoly (n - 1)).eval ℓ * (nScaledPoly (n + 1)).eval ℓ ≤
        (IntExpPoly.compressHi 8 (nScaledBoundHi (n - 1))).eval ℓ *
          (IntExpPoly.compressHi 8 (nScaledBoundHi (n + 1))).eval ℓ :=
      mul_le_mul hbLe hcLe hX0 (le_trans hP0 hbLe)
    have hpos : 0 < (discrPoly n).eval ℓ := by rw [hD_eval]; nlinarith
    rw [isException_def]
    exact not_lt_of_gt (hsign.1.mp hpos)
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdom ⊢
    have hbPos := IntExpPoly.eval_pos_of_dominatesFrom hdom.1.1 hℓ
    have hcPos := IntExpPoly.eval_pos_of_dominatesFrom hdom.1.2 hℓ
    have hQPos := IntExpPoly.eval_pos_of_dominatesFrom hdom.2 hℓ
    have haLe := hsN.2.trans (IntExpPoly.le_eval_compressHi 8 (pairwise_nScaledBound n).2 ℓ)
    have hbLe :=
      (IntExpPoly.eval_compressLo_le 8 (pairwise_nScaledBound (n - 1)).1 ℓ).trans hsPrev.1
    have hcLe :=
      (IntExpPoly.eval_compressLo_le 8 (pairwise_nScaledBound (n + 1)).1 ℓ).trans hsNext.1
    rw [IntExpPoly.eval_merge, IntExpPoly.eval_scale, IntExpPoly.eval_scale,
      IntExpPoly.eval_mulDesc, IntExpPoly.eval_mulDesc] at hQPos
    have hsq : (nScaledPoly n).eval ℓ * (nScaledPoly n).eval ℓ ≤
        (IntExpPoly.compressHi 8 (nScaledBoundHi n)).eval ℓ *
          (IntExpPoly.compressHi 8 (nScaledBoundHi n)).eval ℓ :=
      mul_le_mul haLe haLe hN0 (le_trans hN0 haLe)
    have hprod : (IntExpPoly.compressLo 8 (nScaledBoundLo (n - 1))).eval ℓ *
        (IntExpPoly.compressLo 8 (nScaledBoundLo (n + 1))).eval ℓ ≤
        (nScaledPoly (n - 1)).eval ℓ * (nScaledPoly (n + 1)).eval ℓ :=
      mul_le_mul hbLe hcLe hcPos.le hP0
    have hneg : (discrPoly n).eval ℓ < 0 := by rw [hD_eval]; nlinarith
    exact hsign.2.mp hneg

/-! ### Complete Classification Theorem for $1 \le n \le 20$ -/

private def classifBool (n ℓ : ℕ) : Bool :=
  match n with
  | 1 => decide (2 ≤ ℓ)
  | 3 => decide (2 ≤ ℓ ∧ ℓ ≤ 13)
  | 4 => decide (16 ≤ ℓ)
  | 5 => decide (2 ≤ ℓ ∧ ℓ ≤ 19)
  | 7 => decide (2 ≤ ℓ)
  | 8 => decide (15 ≤ ℓ ∧ ℓ ≤ 26)
  | 9 => decide (2 ≤ ℓ ∧ ℓ ≤ 12)
  | 10 => decide (22 ≤ ℓ)
  | 11 => decide (2 ≤ ℓ ∧ ℓ ≤ 35)
  | 13 => decide ((2 ≤ ℓ ∧ ℓ ≤ 9) ∨ 26 ≤ ℓ)
  | 14 => decide (20 ≤ ℓ ∧ ℓ ≤ 44)
  | 15 => decide (2 ≤ ℓ ∧ ℓ ≤ 8)
  | 16 => decide (29 ≤ ℓ)
  | 17 => decide ((2 ≤ ℓ ∧ ℓ ≤ 6) ∨ (24 ≤ ℓ ∧ ℓ ≤ 54))
  | 19 => decide ((2 ≤ ℓ ∧ ℓ ≤ 4) ∨ 32 ≤ ℓ)
  | 20 => decide (27 ≤ ℓ)
  | _ => false

private def checkClassifFinite : Bool :=
  (List.range 54).all fun i ↦
    let ℓ := i + 1
    let tbl := normNatTable ℓ 21
    (List.range 17).all fun j ↦
      isExcDP ℓ (j + 4) tbl == classifBool (j + 4) ℓ

private lemma checkClassifFinite_eq_true : checkClassifFinite = true := by decide

private lemma classif_four_to_twenty {n ℓ : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) :
    IsException n ℓ ↔ classifBool n ℓ = true := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · refine ⟨fun h ↦ absurd h (not_isException_zero_left n), fun h ↦ ?_⟩
    exfalso; interval_cases n <;> simp [classifBool] at h
  · by_cases h54 : ℓ ≤ 54
    · have hcheck := checkClassifFinite_eq_true
      rw [checkClassifFinite, List.all_eq_true] at hcheck
      have hrow := hcheck (ℓ - 1) (List.mem_range.mpr (by omega))
      rw [show ℓ - 1 + 1 = ℓ by omega, List.all_eq_true] at hrow
      have hcell := hrow (n - 4) (List.mem_range.mpr (by omega))
      rw [show n - 4 + 4 = n by omega, beq_iff_eq] at hcell
      rw [← isExcDP_iff (by omega) (by omega) (by omega) (by decide : 21 ≤ 31), hcell]
    · have h55 : 55 ≤ ℓ := by omega
      have hL0 : (tailSpec n).1 ≤ 55 := by interval_cases n <;> decide
      have htail := tail_cert_sound hn4 hn20 (le_trans hL0 h55)
      interval_cases n
      all_goals
        simp only [tailSpec, classifBool, Bool.false_eq_true, iff_false,
          decide_eq_true_eq, ↓reduceIte] at htail ⊢
        first
        | exact htail
        | exact ⟨fun h ↦ absurd h htail, fun h ↦ by omega⟩
        | exact ⟨fun _ ↦ by omega, fun _ ↦ htail⟩

/-- Complete classification of exceptions for $1 \le n \le 20$ across all $\ell \in \mathbb{N}$
(`main.tex:356–383`). -/
theorem exception_classification_one_to_twenty (n ℓ : ℕ) :
    1 ≤ n → n ≤ 20 →
      (IsException n ℓ ↔
        match n with
        | 1 => 2 ≤ ℓ
        | 2 => False
        | 3 => 2 ≤ ℓ ∧ ℓ ≤ 13
        | 4 => 16 ≤ ℓ
        | 5 => 2 ≤ ℓ ∧ ℓ ≤ 19
        | 6 => False
        | 7 => 2 ≤ ℓ
        | 8 => 15 ≤ ℓ ∧ ℓ ≤ 26
        | 9 => 2 ≤ ℓ ∧ ℓ ≤ 12
        | 10 => 22 ≤ ℓ
        | 11 => 2 ≤ ℓ ∧ ℓ ≤ 35
        | 12 => False
        | 13 => (2 ≤ ℓ ∧ ℓ ≤ 9) ∨ 26 ≤ ℓ
        | 14 => 20 ≤ ℓ ∧ ℓ ≤ 44
        | 15 => 2 ≤ ℓ ∧ ℓ ≤ 8
        | 16 => 29 ≤ ℓ
        | 17 => (2 ≤ ℓ ∧ ℓ ≤ 6) ∨ (24 ≤ ℓ ∧ ℓ ≤ 54)
        | 18 => False
        | 19 => (2 ≤ ℓ ∧ ℓ ≤ 4) ∨ 32 ≤ ℓ
        | 20 => 27 ≤ ℓ
        | _ => False) := by
  intro hn1 hn20
  by_cases hn4 : 4 ≤ n
  · rw [classif_four_to_twenty hn4 hn20]
    interval_cases n <;> simp [classifBool]
  · interval_cases n <;> (conv_rhs => simp)
    · rcases eq_or_ne ℓ 0 with rfl | h0
      · exact ⟨fun h ↦ absurd h (not_isException_zero_left 1), by omega⟩
      · rcases eq_or_ne ℓ 1 with rfl | h1
        · rw [isException_def]; simp
        · rw [isException_def]
          exact ⟨fun _ ↦ by omega, fun _ ↦ commutingPermDiscr_one_right_neg (by omega)⟩
    · rw [iff_false]
      rcases eq_or_ne ℓ 0 with rfl | h0
      · exact not_isException_zero_left 2
      · rcases eq_or_ne ℓ 1 with rfl | h1
        · rw [isException_def]; simp
        · rw [isException_def]; exact not_lt_of_gt (commutingPermDiscr_two_right_pos (by omega))
    · rcases eq_or_ne ℓ 0 with rfl | h0
      · exact ⟨fun h ↦ absurd h (not_isException_zero_left 3), by omega⟩
      · rcases eq_or_ne ℓ 1 with rfl | h1
        · rw [isException_def]; simp
        · rw [isException_def]
          by_cases h13 : ℓ ≤ 13
          · exact ⟨fun _ ↦ ⟨by omega, h13⟩,
              fun _ ↦ commutingPermDiscr_three_right_neg (by omega) h13⟩
          · exact ⟨fun h ↦ absurd h (not_lt_of_gt (commutingPermDiscr_three_right_pos (by omega))),
              by omega⟩

/-- Alias for `exception_classification_one_to_twenty`. -/
alias theorem_klassifikation := exception_classification_one_to_twenty

/-! ### Boundary Sharpness Witnesses for the Classification -/

/-- Boundary sharpness at $n = 4$: $(4, 16)$ is an exception whereas $(4, 15)$ is not. -/
theorem exception_boundary_four : IsException 4 16 ∧ ¬ IsException 4 15 := by
  rw [exception_classification_one_to_twenty 4 16 (by decide) (by decide),
    exception_classification_one_to_twenty 4 15 (by decide) (by decide)]
  simp

/-- Boundary sharpness at $n = 14$: $(14, 44)$ is an exception whereas $(14, 45)$ is not. -/
theorem exception_boundary_fourteen : IsException 14 44 ∧ ¬ IsException 14 45 := by
  rw [exception_classification_one_to_twenty 14 44 (by decide) (by decide),
    exception_classification_one_to_twenty 14 45 (by decide) (by decide)]
  simp

/-- Boundary sharpness at $n = 17$: transitions at $\ell = 23/24$ and $\ell = 54/55$. -/
theorem exception_boundary_seventeen :
    ¬ IsException 17 23 ∧ IsException 17 24 ∧ IsException 17 54 ∧ ¬ IsException 17 55 := by
  rw [exception_classification_one_to_twenty 17 23 (by decide) (by decide),
    exception_classification_one_to_twenty 17 24 (by decide) (by decide),
    exception_classification_one_to_twenty 17 54 (by decide) (by decide),
    exception_classification_one_to_twenty 17 55 (by decide) (by decide)]
  simp

/-- Boundary sharpness at $n = 20$: $(20, 27)$ is an exception whereas $(20, 26)$ is not. -/
theorem exception_boundary_twenty : IsException 20 27 ∧ ¬ IsException 20 26 := by
  rw [exception_classification_one_to_twenty 20 27 (by decide) (by decide),
    exception_classification_one_to_twenty 20 26 (by decide) (by decide)]
  simp

end Papers.arxiv_2403_01441
