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
import Papers.arxiv_2410_13555.ThetaIdentities
import Papers.arxiv_2410_13555.TwoTheta

/-!
# Theta Function Identities, Dissections, and Formal Power Series Lifts for Section 5

Complex theta identities on the open unit disc (`‖q‖ < 1` or `0 < ‖q‖ < 1`) and their formal
`ℤ⟦X⟧` lifts supporting Section 5 (`\ref{AAthm3}`–`\ref{AAthm18}`) of
`pro-3theta-repers.tex` (`arXiv:2410.13555v1`): `fQuadPS` for
$f(q^A, q^B)$, classical
squares and 2-, 3-, 4-, and 5-dissections (`psiC_sq`, `thetaYC_mul_thetaXC_sq`,
`thetaYC_two_dissect`, `phiC_sq`, `phiC_three_dissect`, `psiC_three_dissect`,
`thetaXC_four_dissect`, `phiC_five_dissect`), two-theta product identities (`phiC_mul_psiC`,
`thetaXC_mul_thetaYC`, `two_mul_psiC_mul_psiC_sq`, `phiC_three_mul_thetaYC`, `thetaXC_sq`,
`thetaYC_sq`, `phiC_mul_phiC_three`, `psiC_mul_thetaXC`, `phiC_mul_thetaYC`,
`thetaXC_mul_thetaXC_three`, `thetaYC_mul_thetaYC_three`), and `psiC q * psiC (q ^ c)` dissections
(`c ∈ {3, 5, 7, 15}`).

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555
open PowerSeries

/-! ### Private Arithmetic, `l3`, `thm2`, and `ℤ⟦X⟧` Lifting Helpers -/

private lemma int_mul_succ_div_two_pbt (k : ℤ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd; omega
private lemma int_mul_pred_div_two_pbt (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd; omega
private lemma int_tri_nonneg (k : ℤ) : 0 ≤ k * (k + 1) / 2 := by
  have := int_mul_succ_div_two_pbt k; nlinarith [sq_nonneg k]
private lemma int_triPred_nonneg (k : ℤ) : 0 ≤ k * (k - 1) / 2 := by
  have := int_mul_pred_div_two_pbt k; nlinarith [sq_nonneg k]

private lemma norm_pow_lt_one_pbt {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

private lemma pow_div_ge {q : ℂ} (hq0 : q ≠ 0) (a b : ℕ) (h : b ≤ a := by decide) :
    q ^ a / q ^ b = q ^ (a - b) := by
  have ha : q ^ a = q ^ (a - b) * q ^ b := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [ha, mul_div_cancel_right₀ _ (pow_ne_zero b hq0)]
private lemma pow_div_lt {q : ℂ} (hq0 : q ≠ 0) (a b : ℕ) (h : a ≤ b := by decide) :
    q ^ a / q ^ b = (q ^ (b - a))⁻¹ := by
  have hb : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hb, div_mul_eq_div_div, div_self (pow_ne_zero a hq0), one_div]
private lemma pow_div_one_ge {q : ℂ} (hq0 : q ≠ 0) (a : ℕ) (h : 1 ≤ a := by decide) :
    q ^ a / q = q ^ (a - 1) := by simpa only [pow_one] using pow_div_ge hq0 a 1 h
private lemma pow_div_one_lt {q : ℂ} (hq0 : q ≠ 0) (b : ℕ) (h : 1 ≤ b := by decide) :
    q / q ^ b = (q ^ (b - 1))⁻¹ := by simpa only [pow_one] using pow_div_lt hq0 1 b h

private lemma rF_one_l {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0 := by decide) :
    ramanujanF 1 (q ^ n) = 2 * psiC (q ^ n) := by
  rw [ramanujanF_one_left (norm_pow_lt_one_pbt hq1 hn), ← psiC_def]
private lemma rF_one_r {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0 := by decide) :
    ramanujanF (q ^ n) 1 = 2 * psiC (q ^ n) := by rw [ramanujanF_comm, rF_one_l hq1 n hn]
private lemma rF_comm_p (a b : ℕ) {q : ℂ} :
    ramanujanF (q ^ a) (q ^ b) = ramanujanF (q ^ b) (q ^ a) := ramanujanF_comm _ _

private lemma jacobiTerm_diag {q : ℂ} (hq0 : q ≠ 0) (k : ℤ) :
    QAnalogue.jacobiTerm q q k = q ^ (k ^ 2) := by
  conv_lhs => rw [← zpow_one q]
  rw [jacobiTerm_zpow_quad hq0, show ((1 : ℤ) + 1) * k ^ 2 + (1 - 1) * k = 2 * k ^ 2 by ring,
    Int.mul_ediv_cancel_left _ (by decide)]

private lemma l3_inv {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {r s : ℕ} (hrs : 2 * r < s) :
    ramanujanF ((q ^ r)⁻¹) (q ^ s) = (q ^ r)⁻¹ * ramanujanF (q ^ (s - 2 * r)) (q ^ r) := by
  have h := (l3 (show r < s by omega) hq0 hq1).1
  have hm : (s : ℤ) / ((s : ℤ) - r) = 1 := by
    rw [show (s : ℤ) / ((s : ℤ) - r) = (((s : ℤ) - r) + r) / ((s : ℤ) - r) by congr 1; ring,
      Int.add_ediv_of_dvd_left (dvd_refl _), Int.ediv_self (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  rw [show (s : ℤ) / ((s : ℤ) - r) * ((s : ℤ) - r) - r = ((s - 2 * r : ℕ) : ℤ) by rw [hm]; omega,
    show -((s : ℤ) / ((s : ℤ) - r)) * ((s : ℤ) - r) + s = (r : ℤ) by rw [hm]; ring,
    show (s : ℤ) / ((s : ℤ) - r) * r -
      (s : ℤ) / ((s : ℤ) - r) * ((s : ℤ) / ((s : ℤ) - r) - 1) * ((s : ℤ) - r) / 2 = (r : ℤ) by
      rw [hm]; simp] at h
  simpa only [zpow_neg, zpow_natCast] using h

private lemma mul_l3_inv {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (a r s : ℕ)
    (hrs : 2 * r < s := by decide) (hra : r ≤ a := by decide) :
    q ^ a * ramanujanF ((q ^ r)⁻¹) (q ^ s) =
      q ^ (a - r) * ramanujanF (q ^ (s - 2 * r)) (q ^ r) := by
  have ha : q ^ a = q ^ (a - r) * q ^ r := by rw [← pow_add, Nat.sub_add_cancel hra]
  rw [l3_inv hq0 hq1 hrs, ← mul_assoc, ha, mul_assoc (q ^ (a - r)),
    mul_inv_cancel₀ (pow_ne_zero r hq0), mul_one]
private lemma mul_l3_inv_f {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (a r s : ℕ)
    (hrs : 2 * r < s := by decide) (hra : r ≤ a := by decide) :
    q ^ a * ramanujanF (q ^ s) ((q ^ r)⁻¹) =
      q ^ (a - r) * ramanujanF (q ^ (s - 2 * r)) (q ^ r) := by
  rw [ramanujanF_comm, mul_l3_inv hq0 hq1 a r s hrs hra]
private lemma mul_l3_inv_f1 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (a s : ℕ)
    (hrs : 2 < s := by decide) (ha : 1 ≤ a := by decide) :
    q ^ a * ramanujanF (q ^ s) q⁻¹ = q ^ (a - 1) * ramanujanF (q ^ (s - 2)) q := by
  simpa only [pow_one] using mul_l3_inv_f hq0 hq1 a 1 s (by omega) ha

private lemma rF_psi_r {q : ℂ} (b : ℕ) {a : ℕ} (h : a = 3 * b := by decide) :
    ramanujanF (q ^ a) (q ^ b) = psiC (q ^ b) := by
  subst h; rw [psiC_def, ramanujanF_comm, ← pow_mul, mul_comm b 3]
private lemma rF_psi_l {q : ℂ} (b : ℕ) {a : ℕ} (h : a = 3 * b := by decide) :
    ramanujanF (q ^ b) (q ^ a) = psiC (q ^ b) := by rw [ramanujanF_comm, rF_psi_r b h]
private lemma rF_X_r {q : ℂ} (b : ℕ) {a : ℕ} (h : a = 2 * b := by decide) :
    ramanujanF (q ^ a) (q ^ b) = thetaXC (q ^ b) := by
  subst h; rw [thetaXC_def, ramanujanF_comm, ← pow_mul, mul_comm b 2]
private lemma rF_X_l {q : ℂ} (b : ℕ) {a : ℕ} (h : a = 2 * b := by decide) :
    ramanujanF (q ^ b) (q ^ a) = thetaXC (q ^ b) := by rw [ramanujanF_comm, rF_X_r b h]
private lemma rF_Y_r {q : ℂ} (b : ℕ) {a : ℕ} (h : a = 5 * b := by decide) :
    ramanujanF (q ^ a) (q ^ b) = thetaYC (q ^ b) := by
  subst h; rw [thetaYC_def, ramanujanF_comm, ← pow_mul, mul_comm b 5]
private lemma rF_Y_l {q : ℂ} (b : ℕ) {a : ℕ} (h : a = 5 * b := by decide) :
    ramanujanF (q ^ b) (q ^ a) = thetaYC (q ^ b) := by rw [ramanujanF_comm, rF_Y_r b h]

private lemma phiC_two_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) (hm : m ≠ 0 := by decide) :
    phiC (q ^ m) = phiC (q ^ (4 * m)) + 2 * q ^ m * psiC (q ^ (8 * m)) := by
  have h := phiC_two_dissect (norm_pow_lt_one_pbt hq hm)
  simpa only [← pow_mul, mul_comm m] using h
private lemma psiC_two_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) (hm : m ≠ 0 := by decide) :
    psiC (q ^ m) = ramanujanF (q ^ (10 * m)) (q ^ (6 * m)) +
      q ^ m * ramanujanF (q ^ (14 * m)) (q ^ (2 * m)) := by
  have h := psiC_two_dissect (norm_pow_lt_one_pbt hq hm)
  simpa only [← pow_mul, mul_comm m] using h
private lemma thetaXC_two_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) (hm : m ≠ 0 := by decide) :
    thetaXC (q ^ m) = ramanujanF (q ^ (7 * m)) (q ^ (5 * m)) +
      q ^ m * ramanujanF (q ^ (11 * m)) (q ^ m) := by
  have h := thetaXC_two_dissect (norm_pow_lt_one_pbt hq hm)
  simpa only [← pow_mul, mul_comm m] using h

private noncomputable def thm2Term (r k : ℕ) (s t i j : ℤ) (q : ℂ) (α : ℤ) : ℂ :=
  let S₃ := i + j; let D₃ := i - j; let D := s - t
  q ^ (α * (α * S₃ + D₃) / 2) *
    ramanujanF (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D) / 2))
      (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D) / 2)) *
    ramanujanF (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D) / 2))
      (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D) / 2))

private lemma thm2_sum {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (k r : ℕ) (s t i j : ℤ)
    (l : List ℤ) (hnd : l.Nodup)
    (hs : Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2) = ⟨l, Multiset.coe_nodup.mpr hnd⟩)
    (hr : 0 < r := by decide) (hrk : r < k := by decide)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1 := by decide) (hS : 0 < s + t := by norm_num)
    (hS3 : 0 < i + j := by norm_num)
    (hS_eq : s + t = (r : ℤ) * ((k : ℤ) - r) * (i + j) := by norm_num) :
    ramanujanF (q ^ s) (q ^ t) * ramanujanF (q ^ i) (q ^ j) =
      (l.map (thm2Term r k s t i j q)).sum := by
  have h := thm2 hr hrk hgcd2 hS hS3 hS_eq (Or.inl rfl) hq0 hq1
  rw [hs] at h
  simp only [Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe, Int.cast_one, one_mul, mul_zero,
    zpow_zero, ramanujanFδ_zero, show (1 - (1 : ℤ)) / 2 = 0 by norm_num] at h
  exact h

/-! ### Formal Power Series `fQuadPS` for $f(q^A, q^B)$ -/

/-- Formal power series for $f(q^A, q^B)$ over a semiring $R$. -/
def fQuadPS (A B : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ((Finset.Icc (-(k : ℤ)) k).filter fun n ↦
    ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat = k).card

/-- Definitional unfolding of `fQuadPS`. -/
theorem fQuadPS_def (A B : ℕ) (R : Type*) [Semiring R] :
    fQuadPS A B R = PowerSeries.mk fun k ↦ (((Finset.Icc (-(k : ℤ)) k).filter fun n ↦
      ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat = k).card : R) := rfl

/-- Coefficient of `X ^ k` in `fQuadPS A B R`. -/
theorem coeff_fQuadPS (A B : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    coeff k (fQuadPS A B R) = (((Finset.Icc (-(k : ℤ)) k).filter fun n ↦
      ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat = k).card : R) :=
  coeff_mk k _

/-- Constant coefficient of `fQuadPS A B R` equals `1`. -/
@[simp] theorem constantCoeff_fQuadPS (A B : ℕ) (R : Type*) [Semiring R] :
    constantCoeff (fQuadPS A B R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fQuadPS,
    show (Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).filter (fun n ↦
      ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat = 0) = {0} by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero,
      neg_zero]; exact ⟨fun h ↦ by omega, fun h ↦ by subst h; simp⟩,
    Finset.card_singleton, Nat.cast_one]

/-- Mapping `fQuadPS A B ℤ` to `ℂ⟦X⟧`. -/
@[simp] theorem map_fQuadPS_int (A B : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (fQuadPS A B ℤ) = fQuadPS A B ℂ := by
  ext k; simp [coeff_fQuadPS]

private lemma fQuad_quad_eq (A B : ℕ) (n : ℤ) :
    2 * ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)) =
      ((A : ℤ) + B) * n ^ 2 + ((A : ℤ) - B) * n := by
  linear_combination (A : ℤ) * int_mul_succ_div_two_pbt n + (B : ℤ) * int_mul_pred_div_two_pbt n

private lemma fQuad_nonneg (A B : ℕ) (n : ℤ) :
    0 ≤ (A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2) :=
  add_nonneg (mul_nonneg (Int.natCast_nonneg A) (int_tri_nonneg n))
    (mul_nonneg (Int.natCast_nonneg B) (int_triPred_nonneg n))

/-- `fQuadPS A B ℂ` lies on the open unit disc. -/
theorem onOpenDisc_fQuadPS (A B : ℕ) : (fQuadPS A B ℂ).OnOpenDisc 1 := by
  refine onOpenDisc_of_bddAbove_norm_coeff ⟨2, ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only; rw [coeff_fQuadPS, Complex.norm_natCast]; norm_cast
  set s := (Finset.Icc (-(k : ℤ)) k).filter fun n ↦
    ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat = k
  rcases eq_or_ne k 0 with rfl | hk0
  · refine (Finset.card_le_card (show s ⊆ {0} from fun n hn ↦ ?_)).trans (by simp)
    rw [Finset.mem_filter, Finset.mem_Icc] at hn; simp only [Finset.mem_singleton]; omega
  · by_cases hAB : A + B = 0
    · rw [show s = ∅ from Finset.filter_eq_empty_iff.mpr fun n _ hn ↦
        hk0 (by simpa [show A = 0 by omega, show B = 0 by omega] using hn.symm),
        Finset.card_empty]; omega
    · by_contra hlt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
      have heq : ∀ x ∈ s, ((A : ℤ) + B) * x ^ 2 + ((A : ℤ) - B) * x = 2 * k := fun x hx ↦ by
        rw [Finset.mem_filter] at hx; have h0 := fQuad_nonneg A B x; rw [← fQuad_quad_eq]; omega
      have hlin : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ((A : ℤ) + B) * (x + y) + ((A : ℤ) - B) = 0 :=
        fun x hx y hy hxy ↦ mul_left_cancel₀ (sub_ne_zero.mpr hxy)
          (by linear_combination heq x hx - heq y hy)
      rcases mul_eq_zero.mp (show ((A : ℤ) + B) * (b - c) = 0 by
        linear_combination hlin a ha b hb hab - hlin a ha c hc hac) with h0 | h0
      · exact hAB (by omega)
      · exact hbc (sub_eq_zero.mp h0)

/-- Evaluating `fQuadPS A B ℂ` on `‖q‖ < 1` recovers `ramanujanF (q ^ A) (q ^ B)`. -/
theorem evalAt_fQuadPS {A B : ℕ} (hA : 0 < A) (hB : 0 < B) {q : ℂ} (hq : ‖q‖ < 1) :
    (fQuadPS A B ℂ).evalAt q = ramanujanF (q ^ A) (q ^ B) := by
  let g : ℤ → ℕ := fun n ↦ ((A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2)).toNat
  have hterm : ∀ n : ℤ, q ^ g n = QAnalogue.jacobiTerm (q ^ A) (q ^ B) n := fun n ↦ by
    have h1 := int_tri_nonneg n; have h2 := int_triPred_nonneg n
    have hg : g n = A * (n * (n + 1) / 2).toNat + B * (n * (n - 1) / 2).toNat := by
      rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Int.toNat_of_nonneg (fQuad_nonneg A B n), Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    rw [hg, pow_add, pow_mul, pow_mul, jacobiTerm_eq_zpow_mul_zpow, ← zpow_natCast (q ^ A),
      ← zpow_natCast (q ^ B), Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  have hAB : ‖q ^ A * q ^ B‖ < 1 := by
    rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hfib := ((hasSum_ramanujanF hAB).congr_fun hterm).tsum_fiberwise g
  have hcoe : ∀ k : ℕ, coeff k (fQuadPS A B ℂ) • q ^ k = ∑' n : g ⁻¹' {k}, q ^ g n := by
    intro k; let s : Finset ℤ := (Finset.Icc (-(k : ℤ)) k).filter fun n ↦ g n = k
    have hmem : ∀ n : ℤ, g n = k → n ∈ s := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc]; dsimp only [g] at hn
      have h0 := fQuad_nonneg A B n; have h1 := int_tri_nonneg n; have h2 := int_triPred_nonneg n
      have hsq : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
        have hs1 := int_mul_succ_div_two_pbt n; have hs2 := int_mul_pred_div_two_pbt n; linarith
      have htri : n ^ 2 ≤ (A : ℤ) * (n * (n + 1) / 2) + (B : ℤ) * (n * (n - 1) / 2) := by
        nlinarith
      have hnk : n ^ 2 ≤ (k : ℤ) := by omega
      have habs : |n| ≤ (k : ℤ) := by
        by_contra hlt; push Not at hlt; have h1' : (k : ℤ) + 1 ≤ |n| := by omega
        nlinarith [sq_abs n]
      exact ⟨⟨by linarith [neg_le_abs n], by linarith [le_abs_self n]⟩, hn⟩
    have hset : g ⁻¹' {k} = (s : Set ℤ) := by
      ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe]
      exact ⟨hmem n, fun hn ↦ (Finset.mem_filter.mp hn).2⟩
    have hsum : (∑' n : g ⁻¹' {k}, q ^ g n) = ∑ n : s, q ^ k := by
      rw [hset, tsum_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [(Finset.mem_filter.mp x.2).2]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, coeff_fQuadPS,
      smul_eq_mul]
  exact ((onOpenDisc_fQuadPS A B).hasSum_evalAt hq).unique (hfib.congr_fun hcoe)

/-! ### Private `OnDiscPair` Power-Series Lifting Machinery -/

private def OnDiscPair (f : ℤ⟦X⟧) (F : ℂ → ℂ) : Prop :=
  (f.map (Int.castRingHom ℂ)).OnOpenDisc 1 ∧
    ∀ {q : ℂ}, q ≠ 0 → ‖q‖ < 1 → (f.map (Int.castRingHom ℂ)).evalAt q = F q

private lemma onStd {f : ℤ⟦X⟧} {F : ℂ → ℂ} (hd : (f.map (Int.castRingHom ℂ)).OnOpenDisc 1)
    (he : ∀ {q : ℂ}, ‖q‖ < 1 → (f.map (Int.castRingHom ℂ)).evalAt q = F q) : OnDiscPair f F :=
  ⟨hd, fun _ hq ↦ he hq⟩
private lemma onPhi : OnDiscPair (ramanujanPhi ℤ) phiC :=
  onStd (by simpa using onOpenDisc_ramanujanPhi) (fun hq ↦ by simpa using evalAt_ramanujanPhi hq)
private lemma onPsi : OnDiscPair (ramanujanPsi ℤ) psiC :=
  onStd (by simpa using onOpenDisc_ramanujanPsi) (fun hq ↦ by simpa using evalAt_ramanujanPsi hq)
private lemma onX : OnDiscPair (thetaXPS ℤ) thetaXC :=
  onStd (by simpa using onOpenDisc_thetaXPS) (fun hq ↦ by simpa using evalAt_thetaXPS hq)
private lemma onY : OnDiscPair (thetaYPS ℤ) thetaYC :=
  onStd (by simpa using onOpenDisc_thetaYPS) (fun hq ↦ by simpa using evalAt_thetaYPS hq)
private lemma onFQuad {A B : ℕ} (hA : 0 < A := by decide) (hB : 0 < B := by decide) :
    OnDiscPair (fQuadPS A B ℤ) (fun q ↦ ramanujanF (q ^ A) (q ^ B)) :=
  onStd (by simpa using onOpenDisc_fQuadPS A B) (fun hq ↦ by simpa using evalAt_fQuadPS hA hB hq)
private lemma onVarX : OnDiscPair (X : ℤ⟦X⟧) (fun q ↦ q) := onStd (by simp) (fun _ ↦ by simp)
private lemma onXPow (k : ℕ) : OnDiscPair (X ^ k : ℤ⟦X⟧) (fun q ↦ q ^ k) :=
  onStd (by simpa using onOpenDisc_X_pow k) (fun _ ↦ by simp)
private lemma onNat (c : ℕ) : OnDiscPair (c : ℤ⟦X⟧) (fun _ ↦ (c : ℂ)) :=
  onStd (by rw [map_natCast, ← map_natCast (C (R := ℂ)) c]; exact onOpenDisc_C _)
    (fun _ ↦ by rw [map_natCast, ← map_natCast (C (R := ℂ)) c, evalAt_C]; simp)
private lemma OnDiscPair.exp {m : ℕ} (hm : m ≠ 0) {f : ℤ⟦X⟧} {F : ℂ → ℂ} (hf : OnDiscPair f F) :
    OnDiscPair (expand m hm f) (fun q ↦ F (q ^ m)) :=
  ⟨by rw [map_int_expand]; exact onOpenDisc_expand hm hf.1, fun hq0 hq1 ↦ by
    rw [map_int_expand, evalAt_expand hm hf.1 hq1]
    exact hf.2 (pow_ne_zero m hq0) (norm_pow_lt_one_pbt hq1 hm)⟩
private lemma onPhiE (m : ℕ) (hm : m ≠ 0 := by decide) :
    OnDiscPair (expand m hm (ramanujanPhi ℤ)) (fun q ↦ phiC (q ^ m)) := onPhi.exp hm
private lemma onPsiE (m : ℕ) (hm : m ≠ 0 := by decide) :
    OnDiscPair (expand m hm (ramanujanPsi ℤ)) (fun q ↦ psiC (q ^ m)) := onPsi.exp hm
private lemma onXE (m : ℕ) (hm : m ≠ 0 := by decide) :
    OnDiscPair (expand m hm (thetaXPS ℤ)) (fun q ↦ thetaXC (q ^ m)) := onX.exp hm
private lemma onYE (m : ℕ) (hm : m ≠ 0 := by decide) :
    OnDiscPair (expand m hm (thetaYPS ℤ)) (fun q ↦ thetaYC (q ^ m)) := onY.exp hm
private lemma OnDiscPair.add {f g : ℤ⟦X⟧} {F G : ℂ → ℂ}
    (hf : OnDiscPair f F) (hg : OnDiscPair g G) : OnDiscPair (f + g) (fun q ↦ F q + G q) :=
  ⟨by rw [map_add]; exact hf.1.add hg.1, fun hq0 hq1 ↦ by
    rw [map_add, hf.1.evalAt_add hg.1 hq1, hf.2 hq0 hq1, hg.2 hq0 hq1]⟩
private lemma OnDiscPair.add3 {f g h : ℤ⟦X⟧} {F G H : ℂ → ℂ}
    (hf : OnDiscPair f F) (hg : OnDiscPair g G) (hh : OnDiscPair h H) :
    OnDiscPair (f + g + h) (fun q ↦ F q + G q + H q) := (hf.add hg).add hh
private lemma OnDiscPair.mul {f g : ℤ⟦X⟧} {F G : ℂ → ℂ}
    (hf : OnDiscPair f F) (hg : OnDiscPair g G) : OnDiscPair (f * g) (fun q ↦ F q * G q) :=
  ⟨by rw [map_mul]; exact hf.1.mul hg.1, fun hq0 hq1 ↦ by
    rw [map_mul, hf.1.evalAt_mul hg.1 hq1, hf.2 hq0 hq1, hg.2 hq0 hq1]⟩
private lemma OnDiscPair.pow {f : ℤ⟦X⟧} {F : ℂ → ℂ} (hf : OnDiscPair f F) (k : ℕ) :
    OnDiscPair (f ^ k) (fun q ↦ F q ^ k) :=
  ⟨by rw [map_pow]; exact hf.1.pow k, fun hq0 hq1 ↦ by
    rw [map_pow, onOpenDisc_evalAt_pow hf.1 k hq1, hf.2 hq0 hq1]⟩
private lemma onTerm2 (c a : ℕ) {f g : ℤ⟦X⟧} {F G : ℂ → ℂ}
    (hf : OnDiscPair f F) (hg : OnDiscPair g G) :
    OnDiscPair ((c : ℤ⟦X⟧) * X ^ a * f * g) (fun q ↦ (c : ℂ) * q ^ a * F q * G q) :=
  (((onNat c).mul (onXPow a)).mul hf).mul hg
private lemma onTerm2X (c : ℕ) {f g : ℤ⟦X⟧} {F G : ℂ → ℂ}
    (hf : OnDiscPair f F) (hg : OnDiscPair g G) :
    OnDiscPair ((c : ℤ⟦X⟧) * X * f * g) (fun q ↦ (c : ℂ) * q * F q * G q) :=
  (((onNat c).mul onVarX).mul hf).mul hg
private lemma eq_of_onDiscPair {f g : ℤ⟦X⟧} {F G : ℂ → ℂ} (hf : OnDiscPair f F)
    (hg : OnDiscPair g G) (heq : ∀ {q : ℂ}, q ≠ 0 → ‖q‖ < 1 → F q = G q) : f = g :=
  eq_of_onOpenDisc_map_evalAt_eq hf.1 hg.1 fun q hq0 hq1 ↦ by
    have hq0' : q ≠ 0 := norm_pos_iff.mp hq0; rw [hf.2 hq0' hq1, hg.2 hq0' hq1, heq hq0' hq1]

/-! ### Group 1: Classical Squares, Entry 30(i), and 2-, 3-, 4-, and 5-Dissections -/

/-- Classical square identity $\psi^2(q) = \varphi(q) \psi(q^2)$ (`entry30_i` at $a=b=q$). -/
theorem psiC_sq {q : ℂ} (hq : ‖q‖ < 1) : psiC q ^ 2 = phiC q * psiC (q ^ 2) := by
  have h := entry30_i (a := q) (b := q)
    (by rw [norm_mul, ← sq]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
  simpa only [show q * q ^ 2 = q ^ 3 by ring, show q ^ 2 * q = q ^ 3 by ring,
    show q * q = q ^ 2 by ring, ← sq, ← phiC_def, ← psiC_def] using h

/-- Formal `ℤ⟦X⟧` lift of `psiC_sq`. -/
theorem ramanujanPsi_sq :
    ramanujanPsi ℤ * ramanujanPsi ℤ = ramanujanPhi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPsi.mul onPsi) (onPhi.mul (onPsiE 2)) fun _ hq ↦ by
    simpa only [← sq] using psiC_sq hq

/-- Mixed identity $Y(q) X(q^2) = X(q) \psi(q^3)$ (`entry30_i` at $a=q, b=q^2$). -/
theorem thetaYC_mul_thetaXC_sq {q : ℂ} (hq : ‖q‖ < 1) :
    thetaYC q * thetaXC (q ^ 2) = thetaXC q * psiC (q ^ 3) := by
  have h := entry30_i (a := q) (b := q ^ 2)
    (by rw [norm_mul, norm_pow, ← pow_succ']; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
  simpa only [show q * (q ^ 2) ^ 2 = q ^ 5 by ring, show q ^ 2 * q ^ 2 = (q ^ 2) ^ 2 by ring,
    show q * q ^ 2 = q ^ 3 by ring, ← thetaYC_def, ← thetaXC_def] using h

/-- Formal `ℤ⟦X⟧` lift of `thetaYC_mul_thetaXC_sq`. -/
theorem thetaYPS_mul_expand_two_thetaXPS :
    thetaYPS ℤ * expand 2 (NeZero.ne 2) (thetaXPS ℤ) =
      thetaXPS ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onY.mul (onXE 2)) (onX.mul (onPsiE 3)) fun _ ↦ thetaYC_mul_thetaXC_sq

/-- Two-dissection of $Y(q)$: $Y(q) = X(q^8) + q Y(q^4)$ for $\lVert q \rVert < 1$. -/
theorem thetaYC_two_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    thetaYC q = thetaXC (q ^ 8) + q * thetaYC (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [thetaYC_def, thetaXC_def]
  · have h := ramIden_two (a := q) (b := q ^ 5) hq0
      (by rw [norm_mul, norm_pow, ← pow_succ']; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
    simpa only [← thetaYC_def, show q ^ 3 * q ^ 5 = q ^ 8 by ring,
      show q * (q ^ 5) ^ 3 = (q ^ 8) ^ 2 by ring, show q ^ 5 / q = q ^ 4 by field_simp [hq0],
      show q ^ 5 * (q ^ 5) ^ 3 = (q ^ 4) ^ 5 by ring, ← thetaXC_def] using h

/-- Formal `ℤ⟦X⟧` lift of `thetaYC_two_dissect`. -/
theorem thetaYPS_two_dissect :
    thetaYPS ℤ = expand 8 (NeZero.ne 8) (thetaXPS ℤ) + X * expand 4 (NeZero.ne 4) (thetaYPS ℤ) :=
  eq_of_onDiscPair onY ((onXE 8).add (onVarX.mul (onYE 4))) fun _ ↦ thetaYC_two_dissect

/-- Classical square identity $\varphi^2(q) = \varphi^2(q^2) + 4 q \psi^2(q^4)$. -/
theorem phiC_sq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC q ^ 2 = phiC (q ^ 2) ^ 2 + 4 * q * psiC (q ^ 4) ^ 2 := by
  have h := thm2_sum hq0 hq1 2 1 1 1 1 1 [0, 1] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, ← phiC_def, rF_one_r hq1 4,
    rF_one_l hq1 4] at h; rw [← sq] at h; linear_combination h

/-- Formal `ℤ⟦X⟧` lift of `phiC_sq`. -/
theorem ramanujanPhi_sq :
    ramanujanPhi ℤ ^ 2 = expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 +
      4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) ^ 2 :=
  eq_of_onDiscPair (onPhi.pow 2)
    (((onPhiE 2).pow 2).add (((onNat 4).mul onVarX).mul ((onPsiE 4).pow 2))) phiC_sq

/-- Three-dissection of $\varphi(q)$: $\varphi(q) = \varphi(q^9) + 2 q Y(q^3)$. -/
theorem phiC_three_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q = phiC (q ^ 9) + 2 * q * thetaYC (q ^ 3) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def, thetaYC_def]
  · have h := ramIden (n := 3) (by decide) hq0 hq0
      (by rw [norm_mul, ← sq]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
    dsimp only at h
    simp only [jacobiTerm_diag hq0, ← phiC_def, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [zpow_zero, div_one] at h
    rw [pow_div_one_ge hq0 16, pow_div_one_ge hq0 4, pow_div_ge hq0 25 4, pow_div_one_lt hq0 4,
      mul_l3_inv_f hq0 hq 4 3 21, rF_comm_p 15 3, rF_Y_l 3, ← phiC_def] at h
    norm_num at h; linear_combination h

/-- Three-dissection of $\psi(q)$: $\psi(q) = X(q^3) + q \psi(q^9)$ for $\lVert q \rVert < 1$. -/
theorem psiC_three_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    psiC q = thetaXC (q ^ 3) + q * psiC (q ^ 9) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [psiC_def, thetaXC_def]
  · have h := ramIden (n := 3) (by decide) hq0 (pow_ne_zero 3 hq0)
      (by rw [norm_mul, norm_pow, ← pow_succ']; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
    dsimp only at h; have hq1 : q = q ^ (1 : ℤ) := (zpow_one q).symm
    have hU : ∀ k : ℤ, QAnalogue.jacobiTerm q (q ^ 3) k = q ^ (2 * k ^ 2 - k) := fun k ↦ by
      simp only [← zpow_natCast]; conv_lhs => arg 1; rw [hq1]
      rw [jacobiTerm_zpow_quad hq0, show ((1 : ℤ) + (3 : ℕ)) * k ^ 2 + (1 - (3 : ℕ)) * k =
        2 * (2 * k ^ 2 - k) by ring, Int.mul_ediv_cancel_left _ (by decide)]
    have hV : ∀ k : ℤ, QAnalogue.jacobiTerm (q ^ 3) q k = q ^ (2 * k ^ 2 + k) := fun k ↦ by
      simp only [← zpow_natCast]; conv_lhs => arg 2; rw [hq1]
      rw [jacobiTerm_zpow_quad hq0, show (((3 : ℕ) : ℤ) + 1) * k ^ 2 + (((3 : ℕ) : ℤ) - 1) * k =
        2 * (2 * k ^ 2 + k) by ring, Int.mul_ediv_cancel_left _ (by decide)]
    simp only [hU, hV, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [zpow_zero, div_one] at h
    rw [pow_div_one_ge hq0 28, pow_div_one_ge hq0 10, pow_div_ge hq0 45 6, pow_div_lt hq0 3 6,
      mul_l3_inv_f hq0 hq 6 3 39, rF_psi_r 9, ← psiC_def, rF_comm_p 15 21] at h
    norm_num at h; rw [thetaXC_two_pow hq 3]; linear_combination h

/-- Four-dissection of $X(q)$ in terms of $f(q^A, q^B)$ components. -/
theorem thetaXC_four_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    thetaXC q = ramanujanF (q ^ 22) (q ^ 26) + q * ramanujanF (q ^ 14) (q ^ 34) +
      q ^ 2 * ramanujanF (q ^ 10) (q ^ 38) + q ^ 5 * ramanujanF (q ^ 2) (q ^ 46) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [thetaXC_def]
  · have h1 := ramIden_two (a := q ^ 5) (b := q ^ 7) (pow_ne_zero 5 hq0)
      (by rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
    have h2 := ramIden_two (a := q) (b := q ^ 11) hq0
      (by rw [norm_mul, norm_pow, ← pow_succ']; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
    rw [show (q ^ 5) ^ 3 * q ^ 7 = q ^ 22 by ring, show q ^ 5 * (q ^ 7) ^ 3 = q ^ 26 by ring,
      show q ^ 7 / q ^ 5 = q ^ 2 by field_simp [hq0],
      show (q ^ 5) ^ 5 * (q ^ 7) ^ 3 = q ^ 46 by ring] at h1
    rw [show q ^ 3 * q ^ 11 = q ^ 14 by ring, show q * (q ^ 11) ^ 3 = q ^ 34 by ring,
      show q ^ 11 / q = q ^ 10 by field_simp [hq0],
      show q ^ 5 * (q ^ 11) ^ 3 = q ^ 38 by ring] at h2
    have h0 := thetaXC_two_dissect hq; rw [rF_comm_p 7 5, ramanujanF_comm (q ^ 11) q] at h0
    rw [h1, h2] at h0; rw [h0]; ring

/-- Five-dissection of $\varphi(q)$:
$\varphi(q) = \varphi(q^{25}) + 2 q f(q^{15}, q^{35}) + 2 q^4 f(q^5, q^{45})$. -/
theorem phiC_five_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q = phiC (q ^ 25) + 2 * q * ramanujanF (q ^ 15) (q ^ 35) +
      2 * q ^ 4 * ramanujanF (q ^ 5) (q ^ 45) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def]
  · have h := ramIden (n := 5) (by decide) hq0 hq0
      (by rw [norm_mul, ← sq]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
    dsimp only at h
    simp only [jacobiTerm_diag hq0, ← phiC_def, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [zpow_zero, div_one] at h
    rw [pow_div_one_ge hq0 36, pow_div_one_ge hq0 16, pow_div_ge hq0 49 4, pow_div_ge hq0 9 4,
      pow_div_ge hq0 64 9, pow_div_lt hq0 4 9, pow_div_ge hq0 81 16, pow_div_one_lt hq0 16,
      mul_l3_inv_f hq0 hq 9 5 55, mul_l3_inv_f hq0 hq 16 15 65, rF_comm_p 35 15, rF_comm_p 45 5,
      ← phiC_def] at h; norm_num at h; linear_combination h

/-- Formal `ℤ⟦X⟧` lift of `phiC_five_dissect`. -/
theorem ramanujanPhi_five_dissect :
    ramanujanPhi ℤ = expand 25 (NeZero.ne 25) (ramanujanPhi ℤ) +
      2 * X * fQuadPS 15 35 ℤ + 2 * X ^ 4 * fQuadPS 5 45 ℤ :=
  eq_of_onDiscPair onPhi ((onPhiE 25).add3 (((onNat 2).mul onVarX).mul onFQuad)
    (((onNat 2).mul (onXPow 4)).mul onFQuad)) fun _ ↦ phiC_five_dissect

/-! ### Group 2: Core Two-Theta Product Identities (`thm2`) -/

/-- Product identity $\psi(q) \varphi(q) = X(q) X(q^2) + 2 q \psi(q^3) \psi(q^6)$. -/
theorem phiC_mul_psiC {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * phiC q = thetaXC q * thetaXC (q ^ 2) + 2 * q * psiC (q ^ 3) * psiC (q ^ 6) := by
  have h := thm2_sum hq0 hq1 3 2 3 1 1 1 [-1, 0, 1] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, ← phiC_def, rF_one_r hq1 6,
    rF_one_r hq1 18] at h
  rw [ramanujanF_comm (q ^ 3) q, ← psiC_def, rF_X_r 2, rF_X_l 2, rF_psi_l 3] at h
  rw [thetaXC_two_dissect hq1]; linear_combination h

/-- Formal `ℤ⟦X⟧` lift of `phiC_mul_psiC`. -/
theorem ramanujanPsi_mul_ramanujanPhi :
    ramanujanPsi ℤ * ramanujanPhi ℤ = thetaXPS ℤ * expand 2 (NeZero.ne 2) (thetaXPS ℤ) +
      2 * X * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPsi.mul onPhi) ((onX.mul (onXE 2)).add (onTerm2X 2 (onPsiE 3) (onPsiE 6)))
    phiC_mul_psiC

/-- Product identity
$X(q) Y(q) = X(q^3) X(q^6) + 2 q X(q^6) \psi(q^9) + 2 q^2 \psi(q^{18}) X(q^3)$. -/
theorem thetaXC_mul_thetaYC {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaXC q * thetaYC q = thetaXC (q ^ 3) * thetaXC (q ^ 6) +
      2 * q * thetaXC (q ^ 6) * psiC (q ^ 9) + 2 * q ^ 2 * psiC (q ^ 18) * thetaXC (q ^ 3) := by
  have h := thm2_sum hq0 hq1 3 2 5 1 2 1 [-1, 0, 1] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 9, rF_one_r hq1 18] at h
  rw [ramanujanF_comm (q ^ 5) q, ← thetaYC_def, ramanujanF_comm (q ^ 2) q, ← thetaXC_def,
    rF_X_r 3, rF_X_l 3, rF_X_r 6, rF_X_l 6, mul_comm (thetaYC q)] at h; rw [h]; ring

/-- Product identity $2 \psi(q) \psi(q^2) = X(q) Y(q) + \varphi(q^3) \psi(q^3)$. -/
theorem two_mul_psiC_mul_psiC_sq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    2 * psiC q * psiC (q ^ 2) = thetaXC q * thetaYC q + phiC (q ^ 3) * psiC (q ^ 3) := by
  have h1 := psiC_three_dissect hq1
  have h2 := psiC_three_dissect (norm_pow_lt_one_pbt hq1 (by decide : 2 ≠ 0))
  have h3 := phiC_mul_psiC (pow_ne_zero 3 hq0) (norm_pow_lt_one_pbt hq1 (by decide : 3 ≠ 0))
  simp only [← pow_mul] at h2 h3; norm_num at h2 h3
  rw [h1, h2, thetaXC_mul_thetaYC hq0 hq1, mul_comm (phiC (q ^ 3)), h3]; ring

/-- Formal `ℤ⟦X⟧` lift of `two_mul_psiC_mul_psiC_sq`. -/
theorem two_mul_ramanujanPsi_mul_expand_two :
    2 * ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) = thetaXPS ℤ * thetaYPS ℤ +
      expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (((onNat 2).mul onPsi).mul (onPsiE 2))
    ((onX.mul onY).add ((onPhiE 3).mul (onPsiE 3))) two_mul_psiC_mul_psiC_sq

/-- Product identity $\varphi(q^3) Y(q) = X^2(q^4) + q Y^2(q^2)$. -/
theorem phiC_three_mul_thetaYC {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (q ^ 3) * thetaYC q = thetaXC (q ^ 4) ^ 2 + q * thetaYC (q ^ 2) ^ 2 := by
  have h := thm2_sum hq0 hq1 2 1 3 3 5 1 [0, 1] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, ← phiC_def] at h
  rw [ramanujanF_comm (q ^ 5) q, ← thetaYC_def, rF_X_r 4, rF_X_l 4,
    ramanujanF_comm (q ^ 14) ((q ^ 2)⁻¹), l3_inv hq0 hq1 (by decide : 2 * 2 < 14),
    rF_Y_r 2] at h
  have hq5 : q ^ 5 * ((q ^ 2)⁻¹ * thetaYC (q ^ 2)) * ((q ^ 2)⁻¹ * thetaYC (q ^ 2)) =
      q * thetaYC (q ^ 2) ^ 2 := by rw [show q ^ 5 = q * (q ^ 2) ^ 2 by ring]; field_simp [hq0]
  rw [hq5] at h; rw [h]; ring

/-- Formal `ℤ⟦X⟧` lift of `phiC_three_mul_thetaYC`. -/
theorem expand_three_ramanujanPhi_mul_thetaYPS :
    expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * thetaYPS ℤ =
      expand 4 (NeZero.ne 4) (thetaXPS ℤ) ^ 2 + X * expand 2 (NeZero.ne 2) (thetaYPS ℤ) ^ 2 :=
  eq_of_onDiscPair ((onPhiE 3).mul onY) (((onXE 4).pow 2).add (onVarX.mul ((onYE 2).pow 2)))
    phiC_three_mul_thetaYC

/-- Square identity $X^2(q) = \varphi(q^3) X(q^2) + 2 q \psi(q^6) Y(q)$. -/
theorem thetaXC_sq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaXC q ^ 2 = phiC (q ^ 3) * thetaXC (q ^ 2) + 2 * q * psiC (q ^ 6) * thetaYC q := by
  have h := thm2_sum hq0 hq1 2 1 2 1 2 1 [0, 1] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_l hq1 6] at h
  rw [mul_l3_inv_f1 hq0 hq1 2 7, pow_one, ramanujanF_comm (q ^ 2) q, ← thetaXC_def, rF_X_r 2,
    ← phiC_def, ramanujanF_comm (q ^ 5) q, ← thetaYC_def, ← sq] at h; linear_combination h

/-- Formal `ℤ⟦X⟧` lift of `thetaXC_sq`. -/
theorem thetaXPS_sq :
    thetaXPS ℤ ^ 2 =
      expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * expand 2 (NeZero.ne 2) (thetaXPS ℤ) +
        2 * X * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) * thetaYPS ℤ :=
  eq_of_onDiscPair (onX.pow 2)
    (((onPhiE 3).mul (onXE 2)).add (onTerm2X 2 (onPsiE 6) onY)) thetaXC_sq

/-- Square identity $Y^2(q) = \varphi(q^6) Y(q^2) + 2 q X(q^4) \psi(q^{12})$. -/
theorem thetaYC_sq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaYC q ^ 2 = phiC (q ^ 6) * thetaYC (q ^ 2) + 2 * q * thetaXC (q ^ 4) * psiC (q ^ 12) := by
  have h := thm2_sum hq0 hq1 2 1 5 1 5 1 [0, 1] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_l hq1 12] at h
  rw [mul_l3_inv_f hq0 hq1 5 4 16, pow_one, ramanujanF_comm (q ^ 5) q, ← thetaYC_def, rF_Y_r 2,
    ← phiC_def, rF_X_r 4, ← sq] at h; linear_combination h

/-- Formal `ℤ⟦X⟧` lift of `thetaYC_sq`. -/
theorem thetaYPS_sq :
    thetaYPS ℤ ^ 2 =
      expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 2 (NeZero.ne 2) (thetaYPS ℤ) +
        2 * X * expand 4 (NeZero.ne 4) (thetaXPS ℤ) * expand 12 (NeZero.ne 12) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onY.pow 2)
    (((onPhiE 6).mul (onYE 2)).add (onTerm2X 2 (onXE 4) (onPsiE 12))) thetaYC_sq

/-- Product identity
$\varphi(q)\varphi(q^3) = \varphi(q^4)\varphi(q^{12}) + 2 q \psi(q^2)\psi(q^6) +
4 q^4 \psi(q^8)\psi(q^{24})$. -/
theorem phiC_mul_phiC_three {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC q * phiC (q ^ 3) = phiC (q ^ 4) * phiC (q ^ 12) + 2 * q * psiC (q ^ 2) * psiC (q ^ 6) +
      4 * q ^ 4 * psiC (q ^ 8) * psiC (q ^ 24) := by
  have h := thm2_sum hq0 hq1 4 1 3 3 1 1 [-1, 0, 1, 2] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 8, rF_one_l hq1 24] at h
  rw [rF_psi_r 6 (a := 18), rF_psi_l 6 (a := 18), rF_psi_r 2 (a := 6), rF_psi_l 2 (a := 6),
    ← phiC_def (q ^ 4), ← phiC_def (q ^ 12), ← phiC_def (q ^ 3), ← phiC_def q,
    mul_comm (phiC (q ^ 3)) (phiC q)] at h; rw [h]; ring

/-- Formal `ℤ⟦X⟧` lift of `phiC_mul_phiC_three`. -/
theorem ramanujanPhi_mul_expand_three :
    ramanujanPhi ℤ * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) =
      expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) +
      2 * X * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) +
        4 * X ^ 4 * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) *
          expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPhi.mul (onPhiE 3)) (((onPhiE 4).mul (onPhiE 12)).add3
    (onTerm2X 2 (onPsiE 2) (onPsiE 6)) (onTerm2 4 4 (onPsiE 8) (onPsiE 24))) phiC_mul_phiC_three

/-- Product identity $\psi(q) X(q) = \varphi(q^2) X(q^4) + 2 q \psi(q^4) Y(q^2)$. -/
theorem psiC_mul_thetaXC {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * thetaXC q =
      phiC (q ^ 2) * thetaXC (q ^ 4) + 2 * q * psiC (q ^ 4) * thetaYC (q ^ 2) := by
  have h1 := thm2_sum hq0 hq1 4 1 8 4 2 2 [-1, 0, 1, 2] (by decide) (by decide)
  have h2 := thm2_sum hq0 hq1 4 1 10 2 4 0 [-1, 0, 1, 2] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 4] at h1 h2
  rw [mul_l3_inv_f hq0 hq1 8 2 18, rF_X_r 4, ← phiC_def] at h1
  rw [mul_l3_inv_f hq0 hq1 4 2 18, mul_l3_inv_f hq0 hq1 12 6 22, rF_Y_r 2,
    show q ^ 6 * ramanujanF (q ^ 10) (q ^ 6) * ramanujanF ((q ^ 2)⁻¹) (q ^ 50) =
      q ^ 4 * ramanujanF (q ^ 10) (q ^ 6) * ramanujanF (q ^ 2) (q ^ 46) by
        rw [mul_right_comm, mul_l3_inv hq0 hq1 6 2 50, rF_comm_p 46 2, mul_right_comm]] at h2
  have hsum := congrArg₂ (· + q * ·) h1 h2
  rw [rF_comm_p 6 10, rF_comm_p 38 10, rF_comm_p 26 22, rF_comm_p 34 14] at hsum
  rw [show phiC (q ^ 2) * thetaXC (q ^ 4) + 2 * q * psiC (q ^ 4) * thetaYC (q ^ 2) =
      thetaXC (q ^ 4) * phiC (q ^ 2) + q * (thetaYC (q ^ 2) * (2 * psiC (q ^ 4))) by ring,
    hsum, psiC_two_dissect hq1, thetaXC_four_dissect hq1]; ring

/-- Formal `ℤ⟦X⟧` lift of `psiC_mul_thetaXC`. -/
theorem ramanujanPsi_mul_thetaXPS :
    ramanujanPsi ℤ * thetaXPS ℤ =
      expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (thetaXPS ℤ) +
        2 * X * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) * expand 2 (NeZero.ne 2) (thetaYPS ℤ) :=
  eq_of_onDiscPair (onPsi.mul onX)
    (((onPhiE 2).mul (onXE 4)).add (onTerm2X 2 (onPsiE 4) (onYE 2))) psiC_mul_thetaXC

/-- Product identity
$\varphi(q) Y(q) = \psi(q^2) X(q^2) + q \varphi(q^4) Y(q^4) + 2 q \psi(q^8) X(q^8)$. -/
theorem phiC_mul_thetaYC {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC q * thetaYC q = psiC (q ^ 2) * thetaXC (q ^ 2) +
      q * phiC (q ^ 4) * thetaYC (q ^ 4) + 2 * q * psiC (q ^ 8) * thetaXC (q ^ 8) := by
  have h3 := psiC_mul_thetaXC (pow_ne_zero 2 hq0) (norm_pow_lt_one_pbt hq1 (by decide : 2 ≠ 0))
  simp only [← pow_mul] at h3; norm_num at h3
  rw [phiC_two_dissect hq1, thetaYC_two_dissect hq1]; linear_combination -h3

/-- Formal `ℤ⟦X⟧` lift of `phiC_mul_thetaYC`. -/
theorem ramanujanPhi_mul_thetaYPS :
    ramanujanPhi ℤ * thetaYPS ℤ =
      expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) * expand 2 (NeZero.ne 2) (thetaXPS ℤ) +
        X * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (thetaYPS ℤ) +
        2 * X * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * expand 8 (NeZero.ne 8) (thetaXPS ℤ) :=
  eq_of_onDiscPair (onPhi.mul onY) (((onPsiE 2).mul (onXE 2)).add3
    ((onVarX.mul (onPhiE 4)).mul (onYE 4)) (onTerm2X 2 (onPsiE 8) (onXE 8))) phiC_mul_thetaYC

/-- Product identity
$X(q) X(q^3) = \varphi(q^{18}) X(q^4) + q \psi(q^9) X(q) + 2 q^5 \psi(q^{36}) Y(q^2)$. -/
theorem thetaXC_mul_thetaXC_three {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaXC q * thetaXC (q ^ 3) = phiC (q ^ 18) * thetaXC (q ^ 4) +
      q * psiC (q ^ 9) * thetaXC q + 2 * q ^ 5 * psiC (q ^ 36) * thetaYC (q ^ 2) := by
  have h := thm2_sum hq0 hq1 4 1 6 3 2 1 [-1, 0, 1, 2] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_l hq1 36] at h
  rw [mul_l3_inv_f hq0 hq1 7 2 14, rF_X_r 3, ramanujanF_comm (q ^ 2) q, ← thetaXC_def, rF_X_r 4,
    ← phiC_def, rF_psi_r 9, rF_psi_l 9, rF_Y_r 2, rF_comm_p 5 7] at h
  norm_num at h; rw [mul_comm (thetaXC q), h, thetaXC_two_dissect hq1]; ring

/-- Formal `ℤ⟦X⟧` lift of `thetaXC_mul_thetaXC_three`. -/
theorem thetaXPS_mul_expand_three :
    thetaXPS ℤ * expand 3 (NeZero.ne 3) (thetaXPS ℤ) =
      expand 18 (NeZero.ne 18) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (thetaXPS ℤ) +
        X * expand 9 (NeZero.ne 9) (ramanujanPsi ℤ) * thetaXPS ℤ +
        2 * X ^ 5 * expand 36 (NeZero.ne 36) (ramanujanPsi ℤ) *
          expand 2 (NeZero.ne 2) (thetaYPS ℤ) :=
  eq_of_onDiscPair (onX.mul (onXE 3)) (((onPhiE 18).mul (onXE 4)).add3
    ((onVarX.mul (onPsiE 9)).mul onX) (onTerm2 2 5 (onPsiE 36) (onYE 2)))
    thetaXC_mul_thetaXC_three

/-- Product identity
$Y(q) Y(q^3) = \varphi(q^{36}) Y(q^4) + q \psi(q^{18}) X(q^2) + 2 q^8 \psi(q^{72}) X(q^8)$. -/
theorem thetaYC_mul_thetaYC_three {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaYC q * thetaYC (q ^ 3) = phiC (q ^ 36) * thetaYC (q ^ 4) +
      q * psiC (q ^ 18) * thetaXC (q ^ 2) + 2 * q ^ 8 * psiC (q ^ 72) * thetaXC (q ^ 8) := by
  have h := thm2_sum hq0 hq1 4 1 15 3 5 1 [-1, 0, 1, 2] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_l hq1 72] at h
  rw [mul_l3_inv_f hq0 hq1 5 2 26, mul_l3_inv_f hq0 hq1 16 8 32, rF_Y_r 3,
    ramanujanF_comm (q ^ 5) q, ← thetaYC_def, rF_Y_r 4, ← phiC_def, rF_psi_r 18, rF_psi_l 18,
    rF_X_r 8] at h
  norm_num at h; rw [mul_comm (thetaYC q), h, thetaXC_two_pow hq1 2]; ring

/-- Formal `ℤ⟦X⟧` lift of `thetaYC_mul_thetaYC_three`. -/
theorem thetaYPS_mul_expand_three :
    thetaYPS ℤ * expand 3 (NeZero.ne 3) (thetaYPS ℤ) =
      expand 36 (NeZero.ne 36) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (thetaYPS ℤ) +
        X * expand 18 (NeZero.ne 18) (ramanujanPsi ℤ) * expand 2 (NeZero.ne 2) (thetaXPS ℤ) +
        2 * X ^ 8 * expand 72 (NeZero.ne 72) (ramanujanPsi ℤ) *
          expand 8 (NeZero.ne 8) (thetaXPS ℤ) :=
  eq_of_onDiscPair (onY.mul (onYE 3)) (((onPhiE 36).mul (onYE 4)).add3
    ((onVarX.mul (onPsiE 18)).mul (onXE 2)) (onTerm2 2 8 (onPsiE 72) (onXE 8)))
    thetaYC_mul_thetaYC_three

/-! ### Group 3: `psiC (q) * psiC (q ^ c)` Identities (`c = 3, 5, 7, 15`) -/

/-- Product identity $\psi(q)\psi(q^3) = \varphi(q^6)\psi(q^4) + q\varphi(q^2)\psi(q^{12})$. -/
theorem psiC_mul_psiC_three {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * psiC (q ^ 3) = phiC (q ^ 6) * psiC (q ^ 4) + q * phiC (q ^ 2) * psiC (q ^ 12) := by
  have h := thm2_sum hq0 hq1 4 1 9 3 3 1 [-1, 0, 1, 2] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 16, rF_one_l hq1 48] at h
  rw [mul_l3_inv_f hq0 hq1 10 4 20, rF_psi_r 3, ramanujanF_comm (q ^ 3) q, ← psiC_def,
    rF_psi_r 4, ← phiC_def, ← phiC_def, rF_psi_r 12, rF_psi_l 12] at h
  norm_num at h; rw [mul_comm (psiC q), h, phiC_two_pow hq1 2, phiC_two_pow hq1 6]; ring

/-- Formal `ℤ⟦X⟧` lift of `psiC_mul_psiC_three`. -/
theorem ramanujanPsi_mul_expand_three :
    ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) =
      expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) +
        X * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) * expand 12 (NeZero.ne 12) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPsi.mul (onPsiE 3)) (((onPhiE 6).mul (onPsiE 4)).add
    ((onVarX.mul (onPhiE 2)).mul (onPsiE 12))) psiC_mul_psiC_three

/-- Product identity
$\psi(q)\psi(q^5) = \psi(q^6)\varphi(q^{15}) + q X(q^2) X(q^{40}) + q^6 X(q^2) Y(q^{20})$. -/
theorem psiC_mul_psiC_five_a {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * psiC (q ^ 5) = psiC (q ^ 6) * phiC (q ^ 15) +
      q * thetaXC (q ^ 2) * thetaXC (q ^ 40) + q ^ 6 * thetaXC (q ^ 2) * thetaYC (q ^ 20) := by
  have h := thm2_sum hq0 hq1 6 1 15 5 3 1 [-2, -1, 0, 1, 2, 3] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_l hq1 120] at h
  rw [mul_l3_inv_f hq0 hq1 10 2 26, mul_l3_inv_f hq0 hq1 21 6 30, rF_psi_r 5,
    ramanujanF_comm (q ^ 3) q, ← psiC_def, rF_psi_r 6, ← phiC_def, rF_Y_r 20, rF_Y_l 20,
    rF_X_r 40, rF_X_l 40, rF_comm_p 10 14] at h
  norm_num at h; rw [mul_comm (psiC q), h, phiC_two_pow hq1 15, thetaXC_two_pow hq1 2]; ring

/-- Formal `ℤ⟦X⟧` lift of `psiC_mul_psiC_five_a`. -/
theorem ramanujanPsi_mul_expand_five_a :
    ramanujanPsi ℤ * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ) =
      expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) * expand 15 (NeZero.ne 15) (ramanujanPhi ℤ) +
        X * expand 2 (NeZero.ne 2) (thetaXPS ℤ) * expand 40 (NeZero.ne 40) (thetaXPS ℤ) +
        X ^ 6 * expand 2 (NeZero.ne 2) (thetaXPS ℤ) * expand 20 (NeZero.ne 20) (thetaYPS ℤ) :=
  eq_of_onDiscPair (onPsi.mul (onPsiE 5)) (((onPsiE 6).mul (onPhiE 15)).add3
    ((onVarX.mul (onXE 2)).mul (onXE 40)) (((onXPow 6).mul (onXE 2)).mul (onYE 20)))
    psiC_mul_psiC_five_a

/-- Product identity in explicit 2-dissected form:
$\psi(q)\psi(q^5) = X(q^{10})(X(q^8)+q Y(q^4)) + q^3(\varphi(q^{12})+2 q^3 \psi(q^{24}))
\psi(q^{30})$. -/
theorem psiC_mul_psiC_five_b {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * psiC (q ^ 5) = thetaXC (q ^ 10) * (thetaXC (q ^ 8) + q * thetaYC (q ^ 4)) +
      q ^ 3 * (phiC (q ^ 12) + 2 * q ^ 3 * psiC (q ^ 24)) * psiC (q ^ 30) := by
  have h := thm2_sum hq0 hq1 6 5 15 5 3 1 [-2, -1, 0, 1, 2, 3] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 24] at h
  rw [mul_l3_inv_f hq0 hq1 21 10 130, rF_psi_r 5, ramanujanF_comm (q ^ 3) q, ← psiC_def,
    rF_psi_r 30, rF_psi_l 30, ← phiC_def, rF_Y_r 4, rF_Y_l 4, rF_X_r 8, rF_X_l 8,
    rF_comm_p 50 70] at h; norm_num at h; rw [mul_comm (psiC q), h, thetaXC_two_pow hq1 10]; ring

/-- Formal `ℤ⟦X⟧` lift of `psiC_mul_psiC_five_b`. -/
theorem ramanujanPsi_mul_expand_five_b :
    ramanujanPsi ℤ * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ) =
      expand 10 (NeZero.ne 10) (thetaXPS ℤ) *
          (expand 8 (NeZero.ne 8) (thetaXPS ℤ) + X * expand 4 (NeZero.ne 4) (thetaYPS ℤ)) +
        X ^ 3 * (expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) +
          2 * X ^ 3 * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ)) *
          expand 30 (NeZero.ne 30) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPsi.mul (onPsiE 5)) (((onXE 10).mul ((onXE 8).add
    (onVarX.mul (onYE 4)))).add (((onXPow 3).mul ((onPhiE 12).add
      (((onNat 2).mul (onXPow 3)).mul (onPsiE 24)))).mul (onPsiE 30))) psiC_mul_psiC_five_b

/-- Product identity
$\psi(q)\psi(q^7) = \varphi(q^{28})\psi(q^8) + q^6 \varphi(q^4)\psi(q^{56}) +
q \psi(q^2)\psi(q^{14})$. -/
theorem psiC_mul_psiC_seven {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * psiC (q ^ 7) = phiC (q ^ 28) * psiC (q ^ 8) +
      q ^ 6 * phiC (q ^ 4) * psiC (q ^ 56) + q * psiC (q ^ 2) * psiC (q ^ 14) := by
  have h := thm2_sum hq0 hq1 8 1 21 7 3 1 [-3, -2, -1, 0, 1, 2, 3, 4] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 32, rF_one_l hq1 224] at h
  rw [mul_l3_inv_f hq0 hq1 21 4 36, mul_l3_inv_f hq0 hq1 36 8 40, rF_psi_r 7,
    ramanujanF_comm (q ^ 3) q, ← psiC_def, rF_psi_r 8, ← phiC_def, ← phiC_def, rF_psi_r 56,
    rF_psi_l 56, rF_comm_p 12 20, rF_comm_p 84 140, rF_comm_p 28 196] at h
  norm_num at h; rw [mul_comm (psiC q), h, phiC_two_pow hq1 4, phiC_two_pow hq1 28,
    psiC_two_pow hq1 2, psiC_two_pow hq1 14]; ring

/-- Formal `ℤ⟦X⟧` lift of `psiC_mul_psiC_seven`. -/
theorem ramanujanPsi_mul_expand_seven :
    ramanujanPsi ℤ * expand 7 (NeZero.ne 7) (ramanujanPsi ℤ) =
      expand 28 (NeZero.ne 28) (ramanujanPhi ℤ) * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) +
        X ^ 6 * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
          expand 56 (NeZero.ne 56) (ramanujanPsi ℤ) +
        X * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) * expand 14 (NeZero.ne 14) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPsi.mul (onPsiE 7)) (((onPhiE 28).mul (onPsiE 8)).add3
    (((onXPow 6).mul (onPhiE 4)).mul (onPsiE 56)) ((onVarX.mul (onPsiE 2)).mul (onPsiE 14)))
    psiC_mul_psiC_seven

/-- Product identity
$\psi(q)\psi(q^{15}) = \psi(q^6)\psi(q^{10}) + q \varphi(q^{20})\psi(q^{24}) +
q^3 \varphi(q^{12})\psi(q^{40})$. -/
theorem psiC_mul_psiC_fifteen {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC q * psiC (q ^ 15) = psiC (q ^ 6) * psiC (q ^ 10) +
      q * phiC (q ^ 20) * psiC (q ^ 24) + q ^ 3 * phiC (q ^ 12) * psiC (q ^ 40) := by
  have h := thm2_sum hq0 hq1 8 5 45 15 3 1 [-3, -2, -1, 0, 1, 2, 3, 4] (by decide) (by decide)
  norm_num [thm2Term, zpow_ofNat, zpow_zero, zpow_one, rF_one_r hq1 160, rF_one_r hq1 96] at h
  rw [mul_l3_inv_f hq0 hq1 36 20 180, rF_psi_r 15, ramanujanF_comm (q ^ 3) q, ← psiC_def,
    rF_psi_r 40, rF_psi_l 40, rF_psi_r 24, rF_psi_l 24, ← phiC_def, ← phiC_def, rF_comm_p 60 100,
    rF_comm_p 36 60, rF_comm_p 12 84] at h
  norm_num at h; rw [mul_comm (psiC q), h, phiC_two_pow hq1 12, phiC_two_pow hq1 20,
    psiC_two_pow hq1 6, psiC_two_pow hq1 10]; ring

/-- Formal `ℤ⟦X⟧` lift of `psiC_mul_psiC_fifteen`. -/
theorem ramanujanPsi_mul_expand_fifteen :
    ramanujanPsi ℤ * expand 15 (NeZero.ne 15) (ramanujanPsi ℤ) =
      expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) * expand 10 (NeZero.ne 10) (ramanujanPsi ℤ) +
      X * expand 20 (NeZero.ne 20) (ramanujanPhi ℤ) * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) +
        X ^ 3 * expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
          expand 40 (NeZero.ne 40) (ramanujanPsi ℤ) :=
  eq_of_onDiscPair (onPsi.mul (onPsiE 15)) (((onPsiE 6).mul (onPsiE 10)).add3
    ((onVarX.mul (onPhiE 20)).mul (onPsiE 24)) (((onXPow 3).mul (onPhiE 12)).mul (onPsiE 40)))
    psiC_mul_psiC_fifteen

end Papers.arxiv_2410_13555
