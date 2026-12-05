module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13555.Representations

import Papers.arxiv_2410_13555.MainTheorem
import Papers.arxiv_2410_13555.ThetaIdentities

/-!
# Section 5 Representation Theorems for Squares and Triangular Numbers

Formalization of the first four representation theorems (`Athm1`–`Athm4`) in Section 5 of
`arXiv:2410.13555v1`, together with their examples, modular-dissection remarks, and
representation corollaries (including Sun's, Liouville's, and Panaitopol's theorems) under
standard Lean axioms.

## Main declarations

* `athm1_eq`, `athm1_add`, `athm1_even`, `athm1_odd`, `athm1`: identity for $rT(1,1,1;N)$.
* `athm1_remark_even`, `athm1_remark_odd`, `athm1_remark`, `athm1_exm`: modular-dissection
  remark (with repaired odd index $2N+1$) and numerical check at $N = 5, 10$.
* `sun_sq_sq_tri`, `liouville_one_two_two`, `athm1_cor`: universality of $l^2 + m^2 + t_n$ and
  $t_l + 2 t_m + 2 t_n$.
* `athm2_eq`, `athm2_add`, `athm2`, `athm2_remark`, `sun_sq_one_two_tri`, `athm2_cor`: identity
  for $Rt(1,1,4;N)$, universality of $l^2 + t_m + 2 t_n$, and characterization of
  $l^2 + m^2 + 4 t_n$.
* `athm3_eq`, `athm3_add`, `athm3`, `athm3_remark`: identity for $r(1,1,2;N)$.
* `athm4_eq1`, `athm4_eq2`, `athm4`, `liouville_one_one_two`, `athm3_cor`: identities for
  $T(1,1,2; 4N + j)$ and $r(1,2,4; 2N + j)$, universality of $t_l + t_m + 2 t_n$, and
  Panaitopol's theorem on odd positive integers as $l^2 + m^2 + 2 n^2$.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 5,
  Theorem `\ref{Athm1}` (`\eqref{cor51}`, `\eqref{Ath12}`, lines 850–880), Example
  (lines 883–886), Remark (lines 887–893), Corollary (lines 894–897), Theorem `\ref{Athm2}`
  (`\eqref{cor52}`, `\eqref{Ath22}`, lines 920–963), Theorem `\ref{Athm3}` (lines 972–1008),
  and Theorem `\ref{Athm4}` (`\eqref{Athm5.1}`, `\eqref{Athm6.1}`–`\eqref{Athm6.6}`,
  lines 1009–1053).

## Formalization Notes

* In `arXiv:2410.13555v1` (Section 5, Remark following Theorem `\ref{Athm1}`, line 891), the
  second equation is printed as $rT(1,1,1; 2N) = 4\,T(1,2,2; N)$, which fails at $N = 0$
  ($1 \ne 4$); `athm1_remark_odd` and `athm1_remark` formalize the corrected identity
  $rT(1,1,1; 2N + 1) = 4\,T(1,2,2; N)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open PowerSeries

/-! ### Specialization, Open-Disc Lifting, and Coefficient Extraction Helpers -/

private noncomputable abbrev PhiPS (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (ramanujanPhi ℤ)

private noncomputable abbrev PsiPS (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (ramanujanPsi ℤ)

private lemma ramanujanF_pow_one_eq {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ramanujanF (q ^ m) 1 = 2 * psiC (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hm.ne'
  rw [ramanujanF_comm, ramanujanF_one_left hqm, ← psiC_def]

private lemma ramanujanF_one_pow_eq {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ramanujanF 1 (q ^ m) = 2 * psiC (q ^ m) := by
  rw [ramanujanF_comm, ramanujanF_pow_one_eq hq1 hm]

private lemma ramanujanF_neg_shift {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ramanujanF (q ^ (5 * m)) (q ^ m)⁻¹ = (q ^ m)⁻¹ * psiC (q ^ m) := by
  have hl := (l3 (r := m) (s := 5 * m) (by omega) hq0 hq1).1
  have hdiv : 5 * m / (5 * m - m) = 1 := by
    rw [show 5 * m - m = 4 * m by omega, show 5 * m = m + 4 * m by ring,
      Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
  have hm1 : ((5 * m : ℕ) : ℤ) / (((5 * m : ℕ) : ℤ) - (m : ℤ)) = 1 := by
    rw [show ((5 * m : ℕ) : ℤ) - (m : ℤ) = ((5 * m - m : ℕ) : ℤ) by omega,
      ← Int.natCast_ediv, hdiv]; rfl
  rw [hm1, show 1 * (((5 * m : ℕ) : ℤ) - m) - m = ((3 * m : ℕ) : ℤ) by omega,
    show -1 * (((5 * m : ℕ) : ℤ) - m) + (5 * m : ℕ) = (m : ℤ) by omega,
    show 1 * (m : ℤ) - 1 * (1 - 1) * (((5 * m : ℕ) : ℤ) - m) / 2 = (m : ℤ) by omega] at hl
  rw [← zpow_natCast q m, ← zpow_neg, ← zpow_natCast q (5 * m), ramanujanF_comm, hl, zpow_neg,
    zpow_natCast, zpow_natCast, ramanujanF_comm, mul_comm 3 m, pow_mul, ← psiC_def]

private lemma ramanujanF_neg_shift_symm {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {m : ℕ}
    (hm : 0 < m) : ramanujanF (q ^ m)⁻¹ (q ^ (5 * m)) = (q ^ m)⁻¹ * psiC (q ^ m) := by
  rw [ramanujanF_comm, ramanujanF_neg_shift hq0 hq1 hm]

private lemma mainThm3_k2_r1 {g h i j : ℤ} (hS1 : 0 < g + h) (h2S1 : 2 * (g + h) = i + j)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let S₁ : ℤ := g + h; let D₁ : ℤ := g - h; let S₃ : ℤ := i + j; let D₃ : ℤ := i - j
    ramanujanF (q ^ g) (q ^ h) ^ 2 * ramanujanF (q ^ i) (q ^ j) =
      phiC (q ^ S₁) *
        (ramanujanF (q ^ ((2 * S₃ + D₃ + 2 * D₁) / 2))
            (q ^ ((2 * S₃ - D₃ - 2 * D₁) / 2)) *
          ramanujanF (q ^ ((2 * S₃ - D₃ + 2 * D₁) / 2))
            (q ^ ((2 * S₃ + D₃ - 2 * D₁) / 2)) +
        q ^ ((S₃ + D₃) / 2) *
          ramanujanF (q ^ ((4 * S₃ + D₃ + 2 * D₁) / 2)) (q ^ ((-D₃ - 2 * D₁) / 2)) *
          ramanujanF (q ^ ((-D₃ + 2 * D₁) / 2)) (q ^ ((4 * S₃ + D₃ - 2 * D₁) / 2))) +
      2 * psiC (q ^ S₃) *
        (q ^ g *
          ramanujanF (q ^ ((3 * S₃ + D₃ + 2 * D₁) / 2)) (q ^ ((S₃ - D₃ - 2 * D₁) / 2)) *
          ramanujanF (q ^ ((3 * S₃ - D₃ + 2 * D₁) / 2)) (q ^ ((S₃ + D₃ - 2 * D₁) / 2)) +
        q ^ h *
          ramanujanF (q ^ ((S₃ + D₃ + 2 * D₁) / 2)) (q ^ ((3 * S₃ - D₃ - 2 * D₁) / 2)) *
          ramanujanF (q ^ ((S₃ - D₃ + 2 * D₁) / 2)) (q ^ ((3 * S₃ + D₃ - 2 * D₁) / 2))) := by
  intro S₁ D₁ S₃ D₃
  have hS3 : 0 < i + j := by omega
  have hm := mainThm3 (k := 2) (r := 1) one_pos (by decide) rfl
    hS1 hS1 hS3 rfl (by push_cast; linarith) (ε₁ := 1) (ε₂ := 1) (ε₃ := 1)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_one, one_mul, sub_self, Int.zero_ediv,
    add_zero, zpow_zero, mul_zero, zero_mul, ramanujanFδ_zero] at hm
  rw [show (2 : ℤ) / 2 = 1 by decide, show ((2 : ℤ) + 1) / 2 = 1 by decide,
    show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide),
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton] at hm
  obtain ⟨n₃, hn₃⟩ := Int.eq_ofNat_of_zero_le hS3.le
  have hpsi_pref : ramanujanF (q ^ S₃) 1 = 2 * psiC (q ^ S₃) := by
    dsimp [S₃]; rw [hn₃, zpow_natCast]; exact ramanujanF_pow_one_eq hq1 (by omega)
  rw [show ((2 - 1 : ℤ) * (i + j) + (g - h) - (g - h)) / 2 = S₁ by dsimp [S₁]; omega,
    show ((2 - 1 : ℤ) * (i + j) - (g - h) + (g - h)) / 2 = S₁ by dsimp [S₁]; omega,
    ← phiC_def, show (2 * 1 * (2 - 1 : ℤ) * (i + j) + (g - h) - (g - h)) / 2 = S₃ by
      dsimp [S₃]; omega,
    show (-(g - h) + (g - h)) / 2 = 0 by omega, zpow_zero, hpsi_pref] at hm
  simp only [show (-(2 : ℤ) + 1 + 2 * 1 - 1) = 0 by decide,
    show (2 : ℤ) - 1 - 2 * 1 + 1 = 0 by decide, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, Int.zero_ediv, zpow_zero, one_mul, add_zero] at hm
  rw [show (i + j + (i - j)) / 2 = (S₃ + D₃) / 2 by rfl,
    show (g + h + (g - h)) / 2 = g by omega, show (g + h - (g - h)) / 2 = h by omega] at hm
  have hF : ∀ {a b c d : ℤ}, a = c → b = d →
      ramanujanF (q ^ (a / 2)) (q ^ (b / 2)) = ramanujanF (q ^ (c / 2)) (q ^ (d / 2)) :=
    fun h1 h2 ↦ by rw [h1, h2]
  rw [sq, hm]; dsimp only [S₃, D₃, D₁]
  refine congrArg₂ (· + ·) (congrArg _ (congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (hF (by omega) (by omega)) (hF (by omega) (by omega))) ?_))
    (congrArg _ (congrArg₂ (· + ·) ?_ ?_))
  · exact congrArg₂ (· * ·) (congrArg _ (hF (by omega) (by omega))) (hF (by omega) (by omega))
  · exact congrArg₂ (· * ·) (congrArg _ (hF (by omega) (by omega))) (hF (by omega) (by omega))
  · exact congrArg₂ (· * ·) (congrArg _ (hF (by omega) (by omega))) (hF (by omega) (by omega))

private def EvalDisc (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  (F.map (Int.castRingHom ℂ)).OnOpenDisc 1 ∧
    ∀ q : ℂ, ‖q‖ < 1 → (F.map (Int.castRingHom ℂ)).evalAt q = f q

private lemma evalDisc_PhiPS (m : ℕ) [NeZero m] : EvalDisc (PhiPS m) (fun q ↦ phiC (q ^ m)) :=
  ⟨by rw [map_int_expand, map_ramanujanPhi_int]; exact onOpenDisc_expand_ramanujanPhi _,
   fun _ hq ↦ by rw [map_int_expand, map_ramanujanPhi_int, evalAt_expand_ramanujanPhi _ hq]⟩

private lemma evalDisc_PsiPS (m : ℕ) [NeZero m] : EvalDisc (PsiPS m) (fun q ↦ psiC (q ^ m)) :=
  ⟨by rw [map_int_expand, map_ramanujanPsi_int]; exact onOpenDisc_expand_ramanujanPsi _,
   fun _ hq ↦ by rw [map_int_expand, map_ramanujanPsi_int, evalAt_expand_ramanujanPsi _ hq]⟩

private lemma EvalDisc.add {F G : ℤ⟦X⟧} {f g : ℂ → ℂ} (hF : EvalDisc F f) (hG : EvalDisc G g) :
    EvalDisc (F + G) (fun q ↦ f q + g q) :=
  ⟨by rw [map_add]; exact hF.1.add hG.1,
   fun q hq ↦ by rw [map_add, hF.1.evalAt_add hG.1 hq, hF.2 q hq, hG.2 q hq]⟩

private lemma EvalDisc.mul3 {A B C : ℤ⟦X⟧} {fa fb fc : ℂ → ℂ} (hA : EvalDisc A fa)
    (hB : EvalDisc B fb) (hC : EvalDisc C fc) :
    EvalDisc (A * B * C) (fun q ↦ fa q * fb q * fc q) :=
  ⟨by rw [map_mul, map_mul]; exact (hA.1.mul hB.1).mul hC.1, fun q hq ↦ by
    rw [map_mul, map_mul, (hA.1.mul hB.1).evalAt_mul hC.1 hq, hA.1.evalAt_mul hB.1 hq,
      hA.2 q hq, hB.2 q hq, hC.2 q hq]⟩

private lemma map_int_cast_eq_C (c : ℤ) : ((c : ℤ⟦X⟧).map (Int.castRingHom ℂ)) = C (c : ℂ) := by
  ext n; cases n <;> simp

private lemma EvalDisc.shift {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hF : EvalDisc F f) (c : ℤ) (k : ℕ) :
    EvalDisc (c • (X ^ k * F)) (fun q ↦ (c : ℂ) * (q ^ k * f q)) :=
  ⟨by rw [zsmul_eq_mul, map_mul, map_mul, map_int_cast_eq_C, map_pow, map_X]
      exact (onOpenDisc_C _).mul ((onOpenDisc_X_pow k).mul hF.1),
   fun q hq ↦ by
     rw [zsmul_eq_mul, map_mul, map_mul, map_int_cast_eq_C, map_pow, map_X,
       evalAt_C_mul ((onOpenDisc_X_pow k).mul hF.1) _ hq,
       (onOpenDisc_X_pow k).evalAt_mul hF.1 hq, evalAt_X_pow, hF.2 q hq]⟩

private lemma eq_of_evalDisc {F G : ℤ⟦X⟧} {f g : ℂ → ℂ} (hF : EvalDisc F f) (hG : EvalDisc G g)
    (heq : ∀ q : ℂ, ‖q‖ < 1 → f q = g q) : F = G :=
  eq_of_onOpenDisc_map_evalAt_eq hF.1 hG.1 fun q _ hq ↦ by rw [hF.2 q hq, hG.2 q hq, heq q hq]

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

private lemma PhiPS_mul_eq (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (h : m * n = p) :
    expand m (NeZero.ne m) (PhiPS n) = PhiPS p := by
  subst h; exact expand_expand_eq _ _ _

private lemma PsiPS_mul_eq (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (h : m * n = p) :
    expand m (NeZero.ne m) (PsiPS n) = PsiPS p := by
  subst h; exact expand_expand_eq _ _ _

private lemma expand_mul3 {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (A B C : R⟦X⟧) :
    expand m hm A * expand m hm B * expand m hm C = expand m hm (A * B * C) := by
  rw [← map_mul, ← map_mul]

private lemma coeff_X_pow_mul_T {a₁ a₂ a₃ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (c N : ℕ) :
    coeff N (X ^ c * (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
      expand a₃ ha₃ (ramanujanPsi ℤ))) = (T a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [T_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_T ha₁ ha₂ ha₃) c N

private lemma coeff_X_pow_mul_rT {a₁ a₂ a₃ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (c N : ℕ) :
    coeff N (X ^ c * (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
      expand a₃ ha₃ (ramanujanPsi ℤ))) = (rT a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rT_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_rT ha₁ ha₂ ha₃) c N

private lemma psi_ne_tri {n : ℕ} (hn : n ≤ 5) (h : ∀ k ≤ 3, k * (k + 1) / 2 ≠ n) :
    coeff n (ramanujanPsi ℤ) = 0 :=
  coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ by
    have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    rcases le_or_gt k 3 with hle | hgt <;> [exact h k hle hk; nlinarith]

private lemma phi_ne_sq {n : ℕ} (hn : n ≤ 5) (h : ∀ k ≤ 2, k * k ≠ n) :
    coeff n (ramanujanPhi ℤ) = 0 :=
  coeff_ramanujanPhi_eq_zero ℤ fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 2 with hle | hgt <;> [exact h k hle hk.symm; nlinarith]

private lemma coeff_psi_0 : coeff 0 (ramanujanPsi ℤ) = 1 := coeff_ramanujanPsi_tri ℤ 0
private lemma coeff_psi_1 : coeff 1 (ramanujanPsi ℤ) = 1 := coeff_ramanujanPsi_tri ℤ 1
private lemma coeff_psi_2 : coeff 2 (ramanujanPsi ℤ) = 0 := psi_ne_tri (by decide) (by decide)
private lemma coeff_psi_3 : coeff 3 (ramanujanPsi ℤ) = 1 := coeff_ramanujanPsi_tri ℤ 2
private lemma coeff_psi_4 : coeff 4 (ramanujanPsi ℤ) = 0 := psi_ne_tri (by decide) (by decide)
private lemma coeff_psi_5 : coeff 5 (ramanujanPsi ℤ) = 0 := psi_ne_tri (by decide) (by decide)
private lemma coeff_phi_1 : coeff 1 (ramanujanPhi ℤ) = 2 := coeff_ramanujanPhi_sq ℤ one_ne_zero
private lemma coeff_phi_2 : coeff 2 (ramanujanPhi ℤ) = 0 := phi_ne_sq (by decide) (by decide)
private lemma coeff_phi_3 : coeff 3 (ramanujanPhi ℤ) = 0 := phi_ne_sq (by decide) (by decide)
private lemma coeff_phi_4 : coeff 4 (ramanujanPhi ℤ) = 2 := coeff_ramanujanPhi_sq ℤ two_ne_zero
private lemma coeff_phi_5 : coeff 5 (ramanujanPhi ℤ) = 0 := phi_ne_sq (by decide) (by decide)

private lemma coeff_expand_ite {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧)
    (n : ℕ) : coeff n (expand m hm f) = if n % m = 0 then coeff (n / m) f else 0 := by
  rw [coeff_expand]; simp only [Nat.dvd_iff_mod_eq_zero]

private lemma coeff_mul3_range {F G H : ℤ⟦X⟧} {N : ℕ} :
    coeff N (F * G * H) = ∑ i ∈ Finset.range (N + 1),
      (∑ j ∈ Finset.range (i + 1), coeff j F * coeff (i - j) G) * coeff (N - i) H := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a (F * G) *
    coeff b H)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a F * coeff b G)]

/-! ### Theorem `Athm1`, Example, Remark (Erratum 1 Repaired), and Corollary -/

/-- Theta identity underlying the first representation theorem (`\eqref{cor51}`):
$\varphi(q) \psi^2(q) = \varphi^2(q^2)\psi(q^2) + 4 q \psi(q^2)\psi^2(q^4)$
for $\lVert q \rVert < 1$. -/
theorem athm1_eq {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q * psiC q ^ 2 =
      phiC (q ^ 2) ^ 2 * psiC (q ^ 2) + 4 * q * psiC (q ^ 2) * psiC (q ^ 4) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def, psiC_def]
  · have hm := mainThm3_k2_r1 (g := 1) (h := 0) (i := 1) (j := 1) (by decide) (by decide) hq0 hq
    norm_num at hm
    have hq1 : ramanujanF q 1 = 2 * psiC q := by simpa using ramanujanF_pow_one_eq hq one_pos
    have hneg : ramanujanF (q ^ 5) q⁻¹ = q⁻¹ * psiC q := by
      simpa using ramanujanF_neg_shift hq0 hq one_pos
    rw [hq1, ← phiC_def, ramanujanF_comm (q ^ 3) q, ← psiC_def, hneg,
      ramanujanF_pow_one_eq hq (m := 4) (by decide), ← phiC_def] at hm
    have hcancel : q * (q⁻¹ * psiC q) = psiC q := by field_simp [hq0]
    rw [hcancel] at hm; linear_combination hm / 2

private lemma athm1_ps :
    PhiPS 1 * PsiPS 1 * PsiPS 1 =
      PhiPS 2 * PhiPS 2 * PsiPS 2 + (4 : ℤ) • (X ^ 1 * (PsiPS 2 * PsiPS 4 * PsiPS 4)) :=
  eq_of_evalDisc
    ((evalDisc_PhiPS 1).mul3 (evalDisc_PsiPS 1) (evalDisc_PsiPS 1))
    (((evalDisc_PhiPS 2).mul3 (evalDisc_PhiPS 2) (evalDisc_PsiPS 2)).add
      (((evalDisc_PsiPS 2).mul3 (evalDisc_PsiPS 4) (evalDisc_PsiPS 4)).shift 4 1))
    fun q hq ↦ by have h := athm1_eq hq; simp only [pow_one, Int.cast_ofNat]; linear_combination h

/-- Additive relation (`\eqref{Ath12}`):
$rT(1,1,1; N) = Rt(2,2,2; N) + 4\, T(2,4,4; N - 1)$ for all $N \in \mathbb{N}$. -/
theorem athm1_add (N : ℕ) : rT 1 1 1 N = Rt 2 2 2 N + 4 * T 2 4 4 ((N : ℤ) - 1) := by
  have hc := congrArg (coeff N) athm1_ps
  rw [coeff_rT, map_add, coeff_Rt, map_zsmul, zsmul_eq_mul,
    coeff_X_pow_mul_T (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 4) 1 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Even case of the first representation theorem: $rT(1,1,1; N) = Rt(2,2,2; N)$ when
$2 \mid N$. -/
theorem athm1_even {N : ℕ} (hN : N % 2 = 0) : rT 1 1 1 N = Rt 2 2 2 N := by
  rw [athm1_add N, T_def, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
    (by decide) (by decide) (by decide) (by omega), mul_zero, add_zero]

/-- Odd case of the first representation theorem: $rT(1,1,1; N) = 4\, T(2,4,4; N - 1)$ when
$N \equiv 1 \pmod 2$. -/
theorem athm1_odd {N : ℕ} (hN : N % 2 = 1) : rT 1 1 1 N = 4 * T 2 4 4 ((N : ℤ) - 1) := by
  rw [athm1_add N, Rt_def, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
    (by decide) (by decide) (by decide) (by omega), zero_add]

/-- First representation theorem: for every $N \in \mathbb{N}$,
$rT(1,1,1; N) = Rt(2,2,2; N)$ if $N$ is even and $4\, T(2,4,4; N - 1)$ if $N$ is odd. -/
theorem athm1 (N : ℕ) :
    rT 1 1 1 N = if N % 2 = 0 then Rt 2 2 2 N else 4 * T 2 4 4 ((N : ℤ) - 1) := by
  split_ifs with h
  · exact athm1_even h
  · exact athm1_odd (by omega)

private lemma athm1_dissect :
    PhiPS 1 * PsiPS 1 * PsiPS 1 =
      expand 2 (NeZero.ne 2) (PhiPS 1 * PhiPS 1 * PsiPS 1) +
        X * expand 2 (NeZero.ne 2) ((4 : ℤ) • (PsiPS 1 * PsiPS 2 * PsiPS 2)) := by
  rw [athm1_ps, pow_one]
  simp only [map_mul, map_zsmul, PhiPS_mul_eq 2 1 2 rfl, PsiPS_mul_eq 2 1 2 rfl,
    PsiPS_mul_eq 2 2 4 rfl]
  simp only [zsmul_eq_mul]; ring

/-- Even dissection form of the first representation theorem:
$rT(1,1,1; 2N) = Rt(1,1,1; N)$ for all $N \in \mathbb{N}$. -/
theorem athm1_remark_even (N : ℕ) : rT 1 1 1 (2 * N) = Rt 1 1 1 N := by
  have hc := (coeff_dissect_two athm1_dissect N).1
  rw [coeff_rT, coeff_Rt] at hc; exact Int.natCast_inj.mp hc

/-- Odd dissection form of the first representation theorem (repaired from $2N$ in the paper):
$rT(1,1,1; 2N + 1) = 4\, T(1,2,2; N)$ for all $N \in \mathbb{N}$. -/
theorem athm1_remark_odd (N : ℕ) : rT 1 1 1 (2 * N + 1) = 4 * T 1 2 2 N := by
  have hc := (coeff_dissect_two athm1_dissect N).2
  rw [coeff_rT, map_zsmul, zsmul_eq_mul, coeff_T] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Combined modular dissection form of the first representation theorem (with odd index $2N+1$
repaired from $2N$ in the source remark). -/
theorem athm1_remark (N : ℕ) :
    rT 1 1 1 (2 * N) = Rt 1 1 1 N ∧ rT 1 1 1 (2 * N + 1) = 4 * T 1 2 2 N :=
  ⟨athm1_remark_even N, athm1_remark_odd N⟩

/-- Numerical verification example for the first representation theorem at $N = 5$ and $N = 10$.
-/
theorem athm1_exm :
    rT 1 1 1 5 = 8 ∧ Rt 2 2 2 5 = 0 ∧ T 2 4 4 4 = 2 ∧
      rT 1 1 1 5 = 4 * T 2 4 4 4 ∧ rT 1 1 1 10 = 16 ∧ Rt 2 2 2 10 = 16 := by
  have hT122 : T 1 2 2 ((2 : ℕ) : ℤ) = 2 := by
    refine Int.natCast_inj.mp ?_
    rw [← coeff_T (NeZero.ne 1) (NeZero.ne 2) (NeZero.ne 2) 2, coeff_mul3_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_expand_ite]
    norm_num [coeff_psi_0, coeff_psi_1, coeff_psi_2]
  have hT244 : T 2 4 4 4 = 2 := by
    change T 2 4 4 ((4 : ℕ) : ℤ) = 2
    have hc : (T 2 4 4 ((4 : ℕ) : ℤ) : ℤ) = (T 1 2 2 ((2 : ℕ) : ℤ) : ℤ) := by
      have h22 : expand 2 (NeZero.ne 2) (expand 1 (NeZero.ne 1) (ramanujanPsi ℤ)) =
          expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) := expand_expand_eq _ _ _
      have h24 : expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) =
          expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) := expand_expand_eq _ _ _
      rw [← coeff_T (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 4) 4,
        ← coeff_T (NeZero.ne 1) (NeZero.ne 2) (NeZero.ne 2) 2]
      conv_lhs => rw [← h22, ← h24, expand_mul3, show (4 : ℕ) = 2 * 2 from rfl, coeff_expand_mul]
    exact (Int.natCast_inj.mp hc).trans hT122
  have hRt5 : Rt 2 2 2 5 = 0 := by
    rw [Rt_def]; exact repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
      (by decide) (by decide) (by decide) (by decide)
  have hrT5 : rT 1 1 1 5 = 4 * T 2 4 4 4 := athm1_odd (N := 5) (by decide)
  have hRt111 : Rt 1 1 1 ((5 : ℕ) : ℤ) = 16 := by
    refine Int.natCast_inj.mp ?_
    rw [← coeff_Rt (NeZero.ne 1) (NeZero.ne 1) (NeZero.ne 1) 5, coeff_mul3_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_expand_ite]
    norm_num [coeff_ramanujanPhi_zero, coeff_phi_1, coeff_phi_2, coeff_phi_3, coeff_phi_4,
      coeff_phi_5, coeff_psi_0, coeff_psi_1, coeff_psi_2, coeff_psi_3, coeff_psi_4, coeff_psi_5]
  have hrT10 : rT 1 1 1 10 = 16 := (athm1_remark_even 5).trans hRt111
  have hRt10 : Rt 2 2 2 10 = 16 := (athm1_even (N := 10) (by decide)).symm.trans hrT10
  exact ⟨by omega, hRt5, hT244, hrT5, hrT10, hRt10⟩

/-- **Sun's theorem on $l^2 + m^2 + t_n$**: every $k \in \mathbb{N}$ satisfies
$0 < Rt(1,1,1; k)$. -/
theorem sun_sq_sq_tri (k : ℕ) : 0 < Rt 1 1 1 k := by
  rw [← athm1_remark_even k]; exact sun_sq_two_triangular (2 * k)

/-- **Liouville's theorem on $t_l + 2 t_m + 2 t_n$**: every $k \in \mathbb{N}$ satisfies
$0 < T(1,2,2; k)$. -/
theorem liouville_one_two_two (k : ℕ) : 0 < T 1 2 2 k := by
  have h := sun_sq_two_triangular (2 * k + 1)
  rw [show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; rfl,
    athm1_remark_odd k] at h
  omega

/-- Every $k \in \mathbb{N}$ is representable both as $l^2 + m^2 + t_n$ ($l,m \in \mathbb{Z}$,
$n \in \mathbb{N}$) and as $t_l + 2 t_m + 2 t_n$ ($l,m,n \in \mathbb{N}$). -/
theorem athm1_cor (k : ℕ) :
    (∃ (l m : ℤ) (n : ℕ), sqVal l + sqVal m + triVal n = k) ∧
      (∃ l m n : ℕ, triVal l + 2 * triVal m + 2 * triVal n = k) := by
  have h1 := (Rt_pos_iff one_pos one_pos one_pos k).mp (sun_sq_sq_tri k)
  have h2 := (T_pos_iff one_pos (by decide) (by decide) k).mp (liouville_one_two_two k)
  simpa only [one_mul] using And.intro h1 h2

/-! ### Theorem `Athm2`, Sun's Theorem on $l^2 + t_m + 2 t_n$, and Characterization Corollary -/

/-- Theta identity underlying the second representation theorem (`\eqref{cor52}`):
$\varphi^2(q) \psi(q^4) = \varphi(q^2)\psi^2(q^2) + 4 q \psi(q^4)\psi(q^8)\varphi(q^4)$ for
$\lVert q \rVert < 1$. -/
theorem athm2_eq {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q ^ 2 * psiC (q ^ 4) =
      phiC (q ^ 2) * psiC (q ^ 2) ^ 2 + 4 * q * psiC (q ^ 4) * psiC (q ^ 8) * phiC (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def, psiC_def]
  · have hm := mainThm3_k2_r1 (g := 1) (h := 1) (i := 4) (j := 0) (by decide) (by decide) hq0 hq
    norm_num at hm
    have h62 : ramanujanF (q ^ 6) (q ^ 2) = psiC (q ^ 2) := by
      rw [ramanujanF_comm, show q ^ 6 = (q ^ 2) ^ 3 by ring, ← psiC_def]
    have h26 : ramanujanF (q ^ 2) (q ^ 6) = psiC (q ^ 2) := by
      rw [show q ^ 6 = (q ^ 2) ^ 3 by ring, ← psiC_def]
    rw [← phiC_def, ramanujanF_pow_one_eq hq (m := 4) (by decide), h62, h26,
      ramanujanF_neg_shift hq0 hq (m := 2) (by decide),
      ramanujanF_neg_shift_symm hq0 hq (m := 2) (by decide),
      ramanujanF_pow_one_eq hq (m := 8) (by decide),
      ramanujanF_one_pow_eq hq (m := 8) (by decide), ← phiC_def] at hm
    have hcancel : q ^ 4 * ((q ^ 2)⁻¹ * psiC (q ^ 2)) * ((q ^ 2)⁻¹ * psiC (q ^ 2)) =
        psiC (q ^ 2) ^ 2 := by field_simp [hq0]
    rw [hcancel] at hm; linear_combination hm / 2

private lemma athm2_ps :
    PhiPS 1 * PhiPS 1 * PsiPS 4 =
      PhiPS 2 * PsiPS 2 * PsiPS 2 + (4 : ℤ) • (X ^ 1 * (PhiPS 4 * PsiPS 4 * PsiPS 8)) :=
  eq_of_evalDisc
    ((evalDisc_PhiPS 1).mul3 (evalDisc_PhiPS 1) (evalDisc_PsiPS 4))
    (((evalDisc_PhiPS 2).mul3 (evalDisc_PsiPS 2) (evalDisc_PsiPS 2)).add
      (((evalDisc_PhiPS 4).mul3 (evalDisc_PsiPS 4) (evalDisc_PsiPS 8)).shift 4 1))
    fun q hq ↦ by have h := athm2_eq hq; simp only [pow_one, Int.cast_ofNat]; linear_combination h

/-- Additive relation (`\eqref{Ath22}`):
$Rt(1,1,4; N) = rT(2,2,2; N) + 4\, rT(4,4,8; N - 1)$ for all $N \in \mathbb{N}$. -/
theorem athm2_add (N : ℕ) : Rt 1 1 4 N = rT 2 2 2 N + 4 * rT 4 4 8 ((N : ℤ) - 1) := by
  have hc := congrArg (coeff N) athm2_ps
  rw [coeff_Rt, map_add, coeff_rT, map_zsmul, zsmul_eq_mul,
    coeff_X_pow_mul_rT (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 8) 1 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Second representation theorem: for every $N \in \mathbb{N}$,
$Rt(1,1,4; N) = rT(2,2,2; N)$ when $N$ is even, $4\, rT(4,4,8; N - 1)$ when
$N \equiv 1 \pmod 4$, and $0$ when $N \equiv 3 \pmod 4$. -/
theorem athm2 (N : ℕ) :
    Rt 1 1 4 N =
      if N % 2 = 0 then rT 2 2 2 N
      else if N % 4 = 1 then 4 * rT 4 4 8 ((N : ℤ) - 1)
      else 0 := by
  rw [athm2_add N]; split_ifs with h2 h4
  · rw [rT_def 4 4 8, repCount_eq_zero_of_not_dvd _ _ _ (m := 4)
      (by decide) (by decide) (by decide) (by omega), mul_zero, add_zero]
  · rw [rT_def 2 2 2, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
      (by decide) (by decide) (by decide) (by omega), zero_add]
  · rw [rT_def 2 2 2, rT_def 4 4 8, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
      (by decide) (by decide) (by decide) (by omega),
      repCount_eq_zero_of_not_dvd _ _ _ (m := 4)
      (by decide) (by decide) (by decide) (by omega), mul_zero, add_zero]

/-- Modular dissection form of the second representation theorem:
$Rt(1,1,4; 2N) = rT(1,1,1; N)$, $Rt(1,1,4; 4N + 1) = 4\, rT(1,1,2; N)$, and
$Rt(1,1,4; 4N + 3) = 0$ for all $N \in \mathbb{N}$. -/
theorem athm2_remark (N : ℕ) :
    Rt 1 1 4 (2 * N) = rT 1 1 1 N ∧
      Rt 1 1 4 (4 * N + 1) = 4 * rT 1 1 2 N ∧
      Rt 1 1 4 (4 * N + 3) = 0 := by
  have hps : PhiPS 1 * PhiPS 1 * PsiPS 4 =
      expand 2 (NeZero.ne 2) (PhiPS 1 * PsiPS 1 * PsiPS 1) +
        X * expand 2 (NeZero.ne 2) ((4 : ℤ) • (PhiPS 2 * PsiPS 2 * PsiPS 4)) := by
    rw [athm2_ps, pow_one]
    simp only [map_mul, map_zsmul, PhiPS_mul_eq 2 1 2 rfl, PsiPS_mul_eq 2 1 2 rfl,
      PhiPS_mul_eq 2 2 4 rfl, PsiPS_mul_eq 2 2 4 rfl, PsiPS_mul_eq 2 4 8 rfl]
    simp only [zsmul_eq_mul]; ring
  have h1 : Rt 1 1 4 (2 * N) = rT 1 1 1 N := by
    have hc := (coeff_dissect_two hps N).1
    rw [coeff_Rt, coeff_rT] at hc; exact Int.natCast_inj.mp hc
  have hodd : ∀ M : ℕ, Rt 1 1 4 (2 * M + 1) = 4 * rT 2 2 4 M := fun M ↦ by
    have hc := (coeff_dissect_two hps M).2
    rw [coeff_Rt, map_zsmul, zsmul_eq_mul, coeff_rT] at hc
    exact Int.natCast_inj.mp (by push_cast; exact hc)
  have h2 : Rt 1 1 4 (4 * N + 1) = 4 * rT 1 1 2 N := by
    rw [show 4 * (N : ℤ) + 1 = 2 * ((2 * N : ℕ) : ℤ) + 1 by push_cast; ring, hodd (2 * N)]
    have hc : (rT 2 2 4 ((2 * N : ℕ) : ℤ) : ℤ) = (rT 1 1 2 N : ℤ) := by
      have hp : expand 2 (NeZero.ne 2) (expand 1 (NeZero.ne 1) (ramanujanPhi ℤ)) =
          expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) := expand_expand_eq _ _ _
      have hs1 : expand 2 (NeZero.ne 2) (expand 1 (NeZero.ne 1) (ramanujanPsi ℤ)) =
          expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) := expand_expand_eq _ _ _
      have hs2 : expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) =
          expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) := expand_expand_eq _ _ _
      rw [← coeff_rT (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (2 * N),
        ← coeff_rT (NeZero.ne 1) (NeZero.ne 1) (NeZero.ne 2) N]
      conv_lhs => rw [← hp, ← hs1, ← hs2, expand_mul3, coeff_expand_mul]
    rw [Int.natCast_inj.mp hc]
  have h3 : Rt 1 1 4 (4 * N + 3) = 0 := by
    rw [show 4 * (N : ℤ) + 3 = 2 * ((2 * N + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hodd (2 * N + 1),
      rT_def, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
        (by decide) (by decide) (by decide) (by omega), mul_zero]
  exact ⟨h1, h2, h3⟩

/-- **Sun's theorem on $l^2 + t_m + 2 t_n$**: every $N \in \mathbb{N}$ satisfies
$0 < rT(1,1,2; N)$. -/
theorem sun_sq_one_two_tri (N : ℕ) : 0 < rT 1 1 2 N := by
  have h := exists_sq_sq_four_tri_four_mul_add_one N
  rw [(athm2_remark N).2.1] at h; omega

/-- Characterization of integers representable as $l^2 + m^2 + 4 t_n$ ($l,m,n \in \mathbb{Z}$):
$N \in \mathbb{N}$ is representable iff $N$ is not of the form $4k + 3$. -/
theorem athm2_cor (N : ℕ) :
    (0 < Rt 1 1 4 N ↔ ∀ k : ℕ, N ≠ 4 * k + 3) ∧
      ((∃ l m n : ℤ, l ^ 2 + m ^ 2 + 4 * (n * (n + 1) / 2) = (N : ℤ)) ↔
        ∀ k : ℕ, N ≠ 4 * k + 3) := by
  have hiff : 0 < Rt 1 1 4 N ↔ ∀ k : ℕ, N ≠ 4 * k + 3 := by
    refine ⟨fun h k hk ↦ ?_, fun hne ↦ ?_⟩
    · rw [hk, show ((4 * k + 3 : ℕ) : ℤ) = 4 * (k : ℤ) + 3 by push_cast; rfl,
        (athm2_remark k).2.2] at h; omega
    · rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
      · rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; rfl, (athm2_remark k).1]
        exact sun_sq_two_triangular k
      · have hmod : k % 2 = 0 := by by_contra hk; exact hne (k / 2) (by omega)
        rw [show 2 * k + 1 = 4 * (k / 2) + 1 by omega]
        exact exists_sq_sq_four_tri_four_mul_add_one (k / 2)
  have hex : (∃ l m n : ℤ, l ^ 2 + m ^ 2 + 4 * (n * (n + 1) / 2) = (N : ℤ)) ↔
      0 < Rt 1 1 4 N := by
    rw [Rt_pos_iff one_pos one_pos (by decide : 0 < 4) N]
    constructor
    · rintro ⟨l, m, n, h⟩
      obtain ⟨n', hn'⟩ := triVal_int n
      refine ⟨l, m, n', Int.natCast_inj.mp ?_⟩
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, coe_sqVal, one_mul, hn']; exact h
    · rintro ⟨l, m, n, h⟩
      refine ⟨l, m, (n : ℤ), ?_⟩
      have hn : ((triVal n : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) / 2 := by
        rw [triVal_eq, Int.natCast_ediv]; push_cast; rfl
      have hc := congrArg (Nat.cast : ℕ → ℤ) h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, coe_sqVal,
        one_mul, hn] using hc
  exact ⟨hiff, hex.trans hiff⟩

/-! ### Theorem `Athm3` and Remark -/

/-- Theta identity underlying the third representation theorem:
$\varphi^2(q)\varphi(q^2) = \varphi(q^2)\varphi^2(q^4) + 4 q \psi(q^4)\psi^2(q^2) +
4 q^2 \varphi(q^2)\psi^2(q^8)$ for $\lVert q \rVert < 1$. -/
theorem athm3_eq {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q ^ 2 * phiC (q ^ 2) =
      phiC (q ^ 2) * phiC (q ^ 4) ^ 2 + 4 * q * psiC (q ^ 4) * psiC (q ^ 2) ^ 2 +
        4 * q ^ 2 * phiC (q ^ 2) * psiC (q ^ 8) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def, psiC_def]
  · have hm := mainThm3_k2_r1 (g := 1) (h := 1) (i := 2) (j := 2) (by decide) (by decide) hq0 hq
    norm_num at hm
    have h62 : ramanujanF (q ^ 6) (q ^ 2) = psiC (q ^ 2) := by
      rw [ramanujanF_comm, show q ^ 6 = (q ^ 2) ^ 3 by ring, ← psiC_def]
    have h26 : ramanujanF (q ^ 2) (q ^ 6) = psiC (q ^ 2) := by
      rw [show q ^ 6 = (q ^ 2) ^ 3 by ring, ← psiC_def]
    rw [← phiC_def, ← phiC_def, ← phiC_def, ramanujanF_pow_one_eq hq (m := 8) (by decide),
      ramanujanF_one_pow_eq hq (m := 8) (by decide), h62, h26] at hm
    linear_combination hm

private lemma athm3_ps :
    PhiPS 1 * PhiPS 1 * PhiPS 2 =
      PhiPS 2 * PhiPS 4 * PhiPS 4 +
        (4 : ℤ) • (X ^ 1 * (PsiPS 2 * PsiPS 2 * PsiPS 4)) +
        (4 : ℤ) • (X ^ 2 * (PhiPS 2 * PsiPS 8 * PsiPS 8)) :=
  eq_of_evalDisc
    ((evalDisc_PhiPS 1).mul3 (evalDisc_PhiPS 1) (evalDisc_PhiPS 2))
    ((((evalDisc_PhiPS 2).mul3 (evalDisc_PhiPS 4) (evalDisc_PhiPS 4)).add
      (((evalDisc_PsiPS 2).mul3 (evalDisc_PsiPS 2) (evalDisc_PsiPS 4)).shift 4 1)).add
      (((evalDisc_PhiPS 2).mul3 (evalDisc_PsiPS 8) (evalDisc_PsiPS 8)).shift 4 2))
    fun q hq ↦ by have h := athm3_eq hq; simp only [pow_one, Int.cast_ofNat]; linear_combination h

/-- Additive relation for the third representation theorem:
$r(1,1,2; N) = r(2,4,4; N) + 4\, T(2,2,4; N - 1) + 4\, rT(2,8,8; N - 2)$ for all
$N \in \mathbb{N}$. -/
theorem athm3_add (N : ℕ) :
    r 1 1 2 N = r 2 4 4 N + 4 * T 2 2 4 ((N : ℤ) - 1) + 4 * rT 2 8 8 ((N : ℤ) - 2) := by
  have hc := congrArg (coeff N) athm3_ps
  rw [coeff_r, map_add, map_add, coeff_r, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    coeff_X_pow_mul_T (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) 1 N,
    coeff_X_pow_mul_rT (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 8) 2 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Third representation theorem: for every $N \in \mathbb{N}$,
$r(1,1,2; N) = r(2,4,4; N) + 4\, rT(2,8,8; N - 2)$ if $N$ is even, and $4\, T(2,2,4; N - 1)$
if $N$ is odd. -/
theorem athm3 (N : ℕ) :
    r 1 1 2 N =
      if N % 2 = 0 then r 2 4 4 N + 4 * rT 2 8 8 ((N : ℤ) - 2)
      else 4 * T 2 2 4 ((N : ℤ) - 1) := by
  rw [athm3_add N]; split_ifs with h
  · rw [T_def, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
      (by decide) (by decide) (by decide) (by omega), mul_zero, add_zero]
  · rw [r_def, rT_def, repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
      (by decide) (by decide) (by decide) (by omega),
      repCount_eq_zero_of_not_dvd _ _ _ (m := 2)
      (by decide) (by decide) (by decide) (by omega), zero_add, mul_zero, add_zero]

/-- Modular dissection form of the third representation theorem:
$r(1,1,2; 2N) = r(1,2,2; N) + 4\, rT(1,4,4; N - 1)$ and $r(1,1,2; 2N + 1) = 4\, T(1,1,2; N)$.
-/
theorem athm3_remark (N : ℕ) :
    r 1 1 2 (2 * N) = r 1 2 2 N + 4 * rT 1 4 4 ((N : ℤ) - 1) ∧
      r 1 1 2 (2 * N + 1) = 4 * T 1 1 2 N := by
  have hps : PhiPS 1 * PhiPS 1 * PhiPS 2 =
      expand 2 (NeZero.ne 2) (PhiPS 1 * PhiPS 2 * PhiPS 2 +
          (4 : ℤ) • (X ^ 1 * (PhiPS 1 * PsiPS 4 * PsiPS 4))) +
        X * expand 2 (NeZero.ne 2) ((4 : ℤ) • (PsiPS 1 * PsiPS 1 * PsiPS 2)) := by
    rw [athm3_ps, pow_one]
    simp only [map_add, map_mul, map_zsmul, expand_X, PhiPS_mul_eq 2 1 2 rfl,
      PhiPS_mul_eq 2 2 4 rfl, PsiPS_mul_eq 2 1 2 rfl, PsiPS_mul_eq 2 2 4 rfl,
      PsiPS_mul_eq 2 4 8 rfl]
    simp only [zsmul_eq_mul]; ring
  have hc1 := (coeff_dissect_two hps N).1
  have hc2 := (coeff_dissect_two hps N).2
  rw [coeff_r, map_add, coeff_r, map_zsmul, zsmul_eq_mul,
    coeff_X_pow_mul_rT (NeZero.ne 1) (NeZero.ne 4) (NeZero.ne 4) 1 N] at hc1
  rw [coeff_r, map_zsmul, zsmul_eq_mul, coeff_T] at hc2
  exact ⟨Int.natCast_inj.mp (by push_cast; exact hc1),
    Int.natCast_inj.mp (by push_cast; exact hc2)⟩

/-! ### Theorem `Athm4`, Liouville's Theorem on $t_l + t_m + 2 t_n$, and Panaitopol's Theorem -/

/-- First theta identity underlying the fourth representation theorem (`\eqref{Athm5.1}`):
$\psi^2(q)\psi(q^2) = \varphi(q^4)\psi(q^4)\varphi(q^8) + 2 q \varphi(q^8)\psi(q^4)\psi(q^8) +
2 q^2 \varphi(q^4)\psi(q^4)\psi(q^{16}) + 4 q^3 \psi(q^4)\psi(q^8)\psi(q^{16})$. -/
theorem athm4_eq1 {q : ℂ} (hq : ‖q‖ < 1) :
    psiC q ^ 2 * psiC (q ^ 2) =
      phiC (q ^ 4) * psiC (q ^ 4) * phiC (q ^ 8) +
        2 * q * phiC (q ^ 8) * psiC (q ^ 4) * psiC (q ^ 8) +
        2 * q ^ 2 * phiC (q ^ 4) * psiC (q ^ 4) * psiC (q ^ 16) +
        4 * q ^ 3 * psiC (q ^ 4) * psiC (q ^ 8) * psiC (q ^ 16) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def, psiC_def]
  · have hm := mainThm3_k2_r1 (g := 3) (h := 1) (i := 6) (j := 2) (by decide) (by decide) hq0 hq
    norm_num at hm
    have h62 : ramanujanF (q ^ 6) (q ^ 2) = psiC (q ^ 2) := by
      rw [ramanujanF_comm, show q ^ 6 = (q ^ 2) ^ 3 by ring, ← psiC_def]
    have h12_4 : ramanujanF (q ^ 12) (q ^ 4) = psiC (q ^ 4) := by
      rw [ramanujanF_comm, show q ^ 12 = (q ^ 4) ^ 3 by ring, ← psiC_def]
    have h4_12 : ramanujanF (q ^ 4) (q ^ 12) = psiC (q ^ 4) := by
      rw [show q ^ 12 = (q ^ 4) ^ 3 by ring, ← psiC_def]
    rw [ramanujanF_comm (q ^ 3) q, ← psiC_def, h62, h12_4, h4_12, ← phiC_def,
      ramanujanF_neg_shift hq0 hq (m := 4) (by decide),
      ramanujanF_pow_one_eq hq (m := 16) (by decide),
      ramanujanF_one_pow_eq hq (m := 16) (by decide)] at hm
    have hc : q ^ 6 * ((q ^ 4)⁻¹ * psiC (q ^ 4)) = q ^ 2 * psiC (q ^ 4) := by field_simp [hq0]
    rw [hc] at hm; linear_combination hm

/-- Second theta identity underlying the fourth representation theorem:
$\varphi(q)\varphi(q^2)\varphi(q^4) = \varphi(q^2)\varphi^2(q^4) +
2 q \psi^2(q^2)\psi(q^4)$ for $\lVert q \rVert < 1$. -/
theorem athm4_eq2 {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q * phiC (q ^ 2) * phiC (q ^ 4) =
      phiC (q ^ 2) * phiC (q ^ 4) ^ 2 + 2 * q * psiC (q ^ 2) ^ 2 * psiC (q ^ 4) := by
  have h1 : ∀ {z : ℂ}, ‖z‖ < 1 →
      psiC z ^ 2 * psiC (z ^ 2) = phiC z * phiC (z ^ 2) * psiC (z ^ 4) := fun {z} hz ↦ by
    have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
    have hd2 : phiC (z ^ 2) = phiC (z ^ 8) + 2 * z ^ 2 * psiC (z ^ 16) := by
      simpa [← pow_mul] using phiC_two_dissect hz2
    have hd1 := phiC_two_dissect hz
    calc psiC z ^ 2 * psiC (z ^ 2)
        = (phiC (z ^ 4) * psiC (z ^ 4) + 2 * z * psiC (z ^ 8) * psiC (z ^ 4)) *
            (phiC (z ^ 8) + 2 * z ^ 2 * psiC (z ^ 16)) := by rw [athm4_eq1 hz]; ring
      _ = (phiC (z ^ 4) + 2 * z * psiC (z ^ 8)) * phiC (z ^ 2) * psiC (z ^ 4) := by
          rw [← hd2]; ring
      _ = phiC z * phiC (z ^ 2) * psiC (z ^ 4) := by rw [← hd1]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h2 : psiC (q ^ 2) ^ 2 * psiC (q ^ 4) = phiC (q ^ 2) * phiC (q ^ 4) * psiC (q ^ 8) := by
    simpa [← pow_mul] using h1 hq2
  calc phiC q * phiC (q ^ 2) * phiC (q ^ 4)
      = (phiC (q ^ 4) + 2 * q * psiC (q ^ 8)) * phiC (q ^ 2) * phiC (q ^ 4) := by
        rw [phiC_two_dissect hq]
    _ = phiC (q ^ 2) * phiC (q ^ 4) ^ 2 +
          2 * q * (phiC (q ^ 2) * phiC (q ^ 4) * psiC (q ^ 8)) := by ring
    _ = phiC (q ^ 2) * phiC (q ^ 4) ^ 2 + 2 * q * psiC (q ^ 2) ^ 2 * psiC (q ^ 4) := by
        rw [← h2]; ring

private lemma athm4_ps1 :
    PsiPS 1 * PsiPS 1 * PsiPS 2 =
      PhiPS 4 * PsiPS 4 * PhiPS 8 +
        (2 : ℤ) • (X ^ 1 * (PhiPS 8 * PsiPS 4 * PsiPS 8)) +
        (2 : ℤ) • (X ^ 2 * (PhiPS 4 * PsiPS 4 * PsiPS 16)) +
        (4 : ℤ) • (X ^ 3 * (PsiPS 4 * PsiPS 8 * PsiPS 16)) :=
  eq_of_evalDisc
    ((evalDisc_PsiPS 1).mul3 (evalDisc_PsiPS 1) (evalDisc_PsiPS 2))
    (((((evalDisc_PhiPS 4).mul3 (evalDisc_PsiPS 4) (evalDisc_PhiPS 8)).add
      (((evalDisc_PhiPS 8).mul3 (evalDisc_PsiPS 4) (evalDisc_PsiPS 8)).shift 2 1)).add
      (((evalDisc_PhiPS 4).mul3 (evalDisc_PsiPS 4) (evalDisc_PsiPS 16)).shift 2 2)).add
      (((evalDisc_PsiPS 4).mul3 (evalDisc_PsiPS 8) (evalDisc_PsiPS 16)).shift 4 3))
    fun _ hq ↦ by simp only [pow_one, Int.cast_ofNat]; linear_combination athm4_eq1 hq

private lemma athm4_ps2 :
    PhiPS 1 * PhiPS 2 * PhiPS 4 =
      PhiPS 2 * PhiPS 4 * PhiPS 4 + (2 : ℤ) • (X ^ 1 * (PsiPS 2 * PsiPS 2 * PsiPS 4)) :=
  eq_of_evalDisc
    ((evalDisc_PhiPS 1).mul3 (evalDisc_PhiPS 2) (evalDisc_PhiPS 4))
    (((evalDisc_PhiPS 2).mul3 (evalDisc_PhiPS 4) (evalDisc_PhiPS 4)).add
      (((evalDisc_PsiPS 2).mul3 (evalDisc_PsiPS 2) (evalDisc_PsiPS 4)).shift 2 1))
    fun _ hq ↦ by simp only [pow_one, Int.cast_ofNat]; linear_combination athm4_eq2 hq

/-- Fourth representation theorem (`\label{Athm4}`, `\eqref{Athm6.1}`–`\eqref{Athm6.6}`):
for every $N \in \mathbb{N}$,
1. $T(1,1,2; 4N) = Rt(1,2,1; N)$,
2. $T(1,1,2; 4N + 1) = 2\, rT(2,1,2; N)$,
3. $T(1,1,2; 4N + 2) = 2\, rT(1,1,4; N)$,
4. $T(1,1,2; 4N + 3) = 4\, T(1,2,4; N)$,
5. $r(1,2,4; 2N) = r(1,2,2; N)$,
6. $r(1,2,4; 2N + 1) = 2\, T(1,1,2; N)$. -/
theorem athm4 (N : ℕ) :
    T 1 1 2 (4 * N) = Rt 1 2 1 N ∧
      T 1 1 2 (4 * N + 1) = 2 * rT 2 1 2 N ∧
      T 1 1 2 (4 * N + 2) = 2 * rT 1 1 4 N ∧
      T 1 1 2 (4 * N + 3) = 4 * T 1 2 4 N ∧
      r 1 2 4 (2 * N) = r 1 2 2 N ∧
      r 1 2 4 (2 * N + 1) = 2 * T 1 1 2 N := by
  have hps1 : PsiPS 1 * PsiPS 1 * PsiPS 2 =
      expand 4 (NeZero.ne 4) (PhiPS 1 * PhiPS 2 * PsiPS 1) +
        X * expand 4 (NeZero.ne 4) ((2 : ℤ) • (PhiPS 2 * PsiPS 1 * PsiPS 2)) +
        X ^ 2 * expand 4 (NeZero.ne 4) ((2 : ℤ) • (PhiPS 1 * PsiPS 1 * PsiPS 4)) +
        X ^ 3 * expand 4 (NeZero.ne 4) ((4 : ℤ) • (PsiPS 1 * PsiPS 2 * PsiPS 4)) := by
    rw [athm4_ps1, pow_one]
    simp only [map_mul, map_zsmul, PhiPS_mul_eq 4 1 4 rfl, PsiPS_mul_eq 4 1 4 rfl,
      PhiPS_mul_eq 4 2 8 rfl, PsiPS_mul_eq 4 2 8 rfl, PsiPS_mul_eq 4 4 16 rfl]
    simp only [zsmul_eq_mul]; ring
  have hd4 := coeff_dissect_four hps1 N
  have hps2 : PhiPS 1 * PhiPS 2 * PhiPS 4 =
      expand 2 (NeZero.ne 2) (PhiPS 1 * PhiPS 2 * PhiPS 2) +
        X * expand 2 (NeZero.ne 2) ((2 : ℤ) • (PsiPS 1 * PsiPS 1 * PsiPS 2)) := by
    rw [athm4_ps2, pow_one]
    simp only [map_mul, map_zsmul, PhiPS_mul_eq 2 1 2 rfl, PhiPS_mul_eq 2 2 4 rfl,
      PsiPS_mul_eq 2 1 2 rfl, PsiPS_mul_eq 2 2 4 rfl]
    simp only [zsmul_eq_mul]; ring
  have hd2 := coeff_dissect_two hps2 N
  refine ⟨Int.natCast_inj.mp ?_, Int.natCast_inj.mp ?_, Int.natCast_inj.mp ?_,
    Int.natCast_inj.mp ?_, Int.natCast_inj.mp ?_, Int.natCast_inj.mp ?_⟩
  · have hc := hd4.1; rw [coeff_T, coeff_Rt] at hc; push_cast at hc; exact hc
  · have hc := hd4.2.1; rw [coeff_T, map_zsmul, zsmul_eq_mul, coeff_rT] at hc
    push_cast at hc ⊢; exact hc
  · have hc := hd4.2.2.1; rw [coeff_T, map_zsmul, zsmul_eq_mul, coeff_rT] at hc
    push_cast at hc ⊢; exact hc
  · have hc := hd4.2.2.2; rw [coeff_T, map_zsmul, zsmul_eq_mul, coeff_T] at hc
    push_cast at hc ⊢; exact hc
  · have hc := hd2.1; rw [coeff_r, coeff_r] at hc; push_cast at hc; exact hc
  · have hc := hd2.2; rw [coeff_r, map_zsmul, zsmul_eq_mul, coeff_T] at hc
    push_cast at hc ⊢; exact hc

/-- **Liouville's theorem on $t_l + t_m + 2 t_n$**: every $N \in \mathbb{N}$ satisfies
$0 < T(1,1,2; N)$. -/
theorem liouville_one_one_two (N : ℕ) : 0 < T 1 1 2 N := by
  have h := exists_sq_two_sq_four_sq_two_mul_add_one N
  rw [(athm4 N).2.2.2.2.2] at h; omega

/-- **Panaitopol's theorem** (Corollary to the third representation theorem): every positive odd
integer $N$ satisfies $0 < r(1,1,2; N)$ and can be written as $l^2 + m^2 + 2 n^2$ with
$l, m, n \in \mathbb{Z}$. -/
theorem athm3_cor (N : ℤ) (hpos : 0 < N) (hodd : N % 2 = 1) :
    0 < r 1 1 2 N ∧ ∃ l m n : ℤ, l ^ 2 + m ^ 2 + 2 * n ^ 2 = N := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hk : k = 2 * (k / 2) + 1 := by omega
  have hpos_r : 0 < r 1 1 2 (k : ℤ) := by
    rw [hk, show ((2 * (k / 2) + 1 : ℕ) : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1 by push_cast; rfl,
      (athm3_remark (k / 2)).2]
    exact Nat.mul_pos (by decide) (liouville_one_one_two (k / 2))
  refine ⟨hpos_r, ?_⟩
  obtain ⟨l, m, n, hlmn⟩ := (r_pos_iff one_pos one_pos (by decide : 0 < 2) k).mp hpos_r
  refine ⟨l, m, n, ?_⟩
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hlmn
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, coe_sqVal, one_mul]
    using hcast

end Papers.arxiv_2410_13555
