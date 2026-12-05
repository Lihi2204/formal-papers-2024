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

public import Papers.arxiv_2410_13555.Basic

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Preliminary Theta Function Identities and 2-Dissections

Section 1 and Section 2 preliminary identities for Ramanujan's theta functions: Entry 29(i)
(`lemma1`), Entry 30(iv) (`entry30_iv`), Entry 30(i) (`entry30_i`), the index-shift identity
Lemma 2.2 (`l3`), Ramanujan's Entry 31 (`ramIden`), its 2-dissection (`ramIden_two`), and the
2-dissections of $\varphi(q)$, $\psi(q)$, and $X(q)$.

## Main declarations

* `Papers.arxiv_2410_13555.lemma1`: Ramanujan's Entry 29(i).
* `Papers.arxiv_2410_13555.entry30_iv`, `entry30_i`: Entries 30(iv) and 30(i) (`\eqref{2.10P}`).
* `Papers.arxiv_2410_13555.l3`: Lemma 2.2.
* `Papers.arxiv_2410_13555.ramIden`, `ramIden_two`: Entry 31 (`\eqref{RamIden}`) and
  `\eqref{P2.10}`.
* `Papers.arxiv_2410_13555.phiC_two_dissect`, `psiC_two_dissect`, `thetaXC_two_dissect`:
  2-dissections (`\eqref{varphi=}`, `\eqref{X(q)=}`).

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Eq. `(RamIden)`,
  Lemma 2.1 (`lemma1`), Lemma 2.2 (`l3`), Eq. `(2.10P)`, Eq. `(P2.10)`, Eq. `(varphi=)`, and
  Eq. `(X(q)=)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open QAnalogue

private lemma int_mul_succ_div_two_ti (k : ℤ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd; omega

private lemma int_mul_pred_div_two_ti (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd; omega

private lemma neg_one_zpow_natAbs_ti (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  cases n with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, Int.natAbs_negSucc]

private lemma jacobiTerm_mul_jacobiTerm_of_eq {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (h : a * b = c * d) (L M : ℤ) :
    QAnalogue.jacobiTerm a b (L + M) * QAnalogue.jacobiTerm c d (L - M) =
      QAnalogue.jacobiTerm (a * c) (b * d) L * QAnalogue.jacobiTerm (a * d) (b * c) M := by
  rw [jacobiTerm_eq_zpow_mul_zpow, jacobiTerm_eq_zpow_mul_zpow, jacobiTerm_eq_zpow_mul_zpow,
    jacobiTerm_eq_zpow_mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow]
  have h1 := int_mul_succ_div_two_ti L; have h2 := int_mul_pred_div_two_ti L
  have h3 := int_mul_succ_div_two_ti M; have h4 := int_mul_pred_div_two_ti M
  have h5 := int_mul_succ_div_two_ti (L + M); have h6 := int_mul_pred_div_two_ti (L + M)
  have h7 := int_mul_succ_div_two_ti (L - M); have h8 := int_mul_pred_div_two_ti (L - M)
  have hL : (L + M) * (L + M + 1) / 2 =
      L * (L + 1) / 2 + M * (M + 1) / 2 + L * M := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0); linarith
  have hR1 : (L - M) * (L - M + 1) / 2 =
      L * (L + 1) / 2 + M * (M - 1) / 2 - L * M := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0); linarith
  have hR2 : (L + M) * (L + M - 1) / 2 =
      L * (L - 1) / 2 + M * (M - 1) / 2 + L * M := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0); linarith
  have hR3 : (L - M) * (L - M - 1) / 2 =
      L * (L - 1) / 2 + M * (M + 1) / 2 - L * M := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0); linarith
  have hLM_a : a ^ ((L + M) * (L + M + 1) / 2) =
      a ^ (L * (L + 1) / 2) * a ^ (M * (M + 1) / 2) * a ^ (L * M) := by
    rw [hL, zpow_add₀ ha, zpow_add₀ ha]
  have hLM_b : b ^ ((L + M) * (L + M - 1) / 2) =
      b ^ (L * (L - 1) / 2) * b ^ (M * (M - 1) / 2) * b ^ (L * M) := by
    rw [hR2, zpow_add₀ hb, zpow_add₀ hb]
  have hLM_c : c ^ ((L - M) * (L - M + 1) / 2) =
      c ^ (L * (L + 1) / 2) * c ^ (M * (M - 1) / 2) * (c ^ (L * M))⁻¹ := by
    rw [hR1, zpow_sub₀ hc, zpow_add₀ hc, div_eq_mul_inv]
  have hLM_d : d ^ ((L - M) * (L - M - 1) / 2) =
      d ^ (L * (L - 1) / 2) * d ^ (M * (M + 1) / 2) * (d ^ (L * M))⁻¹ := by
    rw [hR3, zpow_sub₀ hd, zpow_add₀ hd, div_eq_mul_inv]
  rw [hLM_a, hLM_b, hLM_c, hLM_d]
  have hab_cd : (a * b) ^ (L * M) = (c * d) ^ (L * M) := by rw [h]
  rw [mul_zpow, mul_zpow] at hab_cd
  have hc0 : c ^ (L * M) ≠ 0 := zpow_ne_zero _ hc
  have hd0 : d ^ (L * M) ≠ 0 := zpow_ne_zero _ hd
  have hcl : (a ^ (L * M) * b ^ (L * M)) * (c ^ (L * M))⁻¹ * (d ^ (L * M))⁻¹ = 1 := by
    rw [hab_cd]; field_simp [hc0, hd0]
  calc (a ^ (L * (L + 1) / 2) * a ^ (M * (M + 1) / 2) * a ^ (L * M) *
          (b ^ (L * (L - 1) / 2) * b ^ (M * (M - 1) / 2) * b ^ (L * M))) *
        (c ^ (L * (L + 1) / 2) * c ^ (M * (M - 1) / 2) * (c ^ (L * M))⁻¹ *
          (d ^ (L * (L - 1) / 2) * d ^ (M * (M + 1) / 2) * (d ^ (L * M))⁻¹))
      = (a ^ (L * (L + 1) / 2) * c ^ (L * (L + 1) / 2) *
          (b ^ (L * (L - 1) / 2) * d ^ (L * (L - 1) / 2))) *
          (a ^ (M * (M + 1) / 2) * d ^ (M * (M + 1) / 2) *
          (b ^ (M * (M - 1) / 2) * c ^ (M * (M - 1) / 2))) *
          ((a ^ (L * M) * b ^ (L * M)) * (c ^ (L * M))⁻¹ * (d ^ (L * M))⁻¹) := by ring
    _ = (a ^ (L * (L + 1) / 2) * c ^ (L * (L + 1) / 2) *
          (b ^ (L * (L - 1) / 2) * d ^ (L * (L - 1) / 2))) *
          (a ^ (M * (M + 1) / 2) * d ^ (M * (M + 1) / 2) *
          (b ^ (M * (M - 1) / 2) * c ^ (M * (M - 1) / 2))) := by rw [hcl, mul_one]

/-- Ramanujan's Entry 29(i): if $ab = cd$ and $\lVert ab \rVert < 1$, then
$f(a,b) f(c,d) + f(-a,-b) f(-c,-d) = 2 f(ac,bd) f(ad,bc)$. -/
theorem lemma1 {a b c d : ℂ} (hab : ‖a * b‖ < 1) (heq : a * b = c * d) :
    ramanujanF a b * ramanujanF c d + ramanujanF (-a) (-b) * ramanujanF (-c) (-d) =
      2 * ramanujanF (a * c) (b * d) * ramanujanF (a * d) (b * c) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul] at heq ⊢
    rcases mul_eq_zero.mp heq.symm with rfl | rfl <;> simp <;> ring
  · by_cases hb : b = 0
    · subst hb; simp only [mul_zero] at heq ⊢
      rcases mul_eq_zero.mp heq.symm with rfl | rfl <;> simp <;> ring
    · have hcd0 : c * d ≠ 0 := heq ▸ mul_ne_zero ha hb
      have hc : c ≠ 0 := left_ne_zero_of_mul hcd0
      have hd : d ≠ 0 := right_ne_zero_of_mul hcd0
      have hcd : ‖c * d‖ < 1 := heq ▸ hab
      have hac : ‖(a * c) * (b * d)‖ < 1 := by
        rw [show (a * c) * (b * d) = (a * b) * (c * d) by ring, norm_mul, ← heq, ← sq]
        exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero
      have had : ‖(a * d) * (b * c)‖ < 1 := by
        rw [show (a * d) * (b * c) = (a * b) * (c * d) by ring, norm_mul, ← heq, ← sq]
        exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero
      have hsn1 : Summable fun p : ℤ × ℤ ↦
          ‖QAnalogue.jacobiTerm a b p.1 * QAnalogue.jacobiTerm c d p.2‖ :=
        (summable_norm_jacobiTerm hab).mul_norm (summable_norm_jacobiTerm hcd)
      have hp1 : ramanujanF a b * ramanujanF c d =
          ∑' p : ℤ × ℤ, QAnalogue.jacobiTerm a b p.1 * QAnalogue.jacobiTerm c d p.2 := by
        rw [ramanujanF_def, ramanujanF_def]
        exact tsum_mul_tsum_of_summable_norm (summable_norm_jacobiTerm hab)
          (summable_norm_jacobiTerm hcd)
      have hp2 : ramanujanF (-a) (-b) * ramanujanF (-c) (-d) =
          ∑' p : ℤ × ℤ, (-1 : ℂ) ^ (p.1 + p.2) *
            (QAnalogue.jacobiTerm a b p.1 * QAnalogue.jacobiTerm c d p.2) := by
        rw [ramanujanF_def, ramanujanF_def, tsum_mul_tsum_of_summable_norm
          (summable_norm_jacobiTerm (by simpa using hab))
          (summable_norm_jacobiTerm (by simpa using hcd))]
        refine tsum_congr fun p ↦ ?_
        rw [jacobiTerm_neg_neg, jacobiTerm_neg_neg, ← neg_one_zpow_natAbs_ti p.1,
          ← neg_one_zpow_natAbs_ti p.2, zpow_add₀ (by norm_num)]; ring
      have hs_alt : Summable fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ (p.1 + p.2) *
          (QAnalogue.jacobiTerm a b p.1 * QAnalogue.jacobiTerm c d p.2) := by
        refine Summable.of_norm (hsn1.congr fun p ↦ ?_)
        conv_rhs => rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      rw [hp1, hp2, ← hsn1.of_norm.tsum_add hs_alt]
      let e : Bool × ℤ × ℤ ≃ ℤ × ℤ :=
        { toFun := fun q ↦ if q.1 then (q.2.1 + q.2.2 + 1, q.2.1 - q.2.2)
            else (q.2.1 + q.2.2, q.2.1 - q.2.2)
          invFun := fun p ↦ if (p.1 + p.2) % 2 = 0
            then (false, ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
            else (true, ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2))
          left_inv := by
            rintro ⟨_ | _, L, M⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, show (L + M + (L - M)) % 2 = 0 by omega]
              ext <;> dsimp only <;> omega
            · simp only [↓reduceIte, show (L + M + 1 + (L - M)) % 2 ≠ 0 by omega]
              ext <;> dsimp only <;> omega
          right_inv := by
            rintro ⟨m, n⟩; by_cases h0 : (m + n) % 2 = 0 <;> simp [h0] <;> constructor <;> omega }
      have hs_add := hsn1.of_norm.add hs_alt
      have hre : (∑' p : ℤ × ℤ, (QAnalogue.jacobiTerm a b p.1 * QAnalogue.jacobiTerm c d p.2 +
          (-1 : ℂ) ^ (p.1 + p.2) *
            (QAnalogue.jacobiTerm a b p.1 * QAnalogue.jacobiTerm c d p.2))) =
          ∑' q : Bool × ℤ × ℤ,
            (QAnalogue.jacobiTerm a b (e q).1 * QAnalogue.jacobiTerm c d (e q).2 +
              (-1 : ℂ) ^ ((e q).1 + (e q).2) *
                (QAnalogue.jacobiTerm a b (e q).1 * QAnalogue.jacobiTerm c d (e q).2)) :=
        (e.tsum_eq _).symm
      have hts := (e.summable_iff.mpr hs_add).tsum_prod
      dsimp only [Function.comp_apply] at hts
      rw [hre, hts, tsum_fintype, Fintype.sum_bool]
      have hodd0 : (∑' q : ℤ × ℤ,
          (QAnalogue.jacobiTerm a b (e (true, q)).1 * QAnalogue.jacobiTerm c d (e (true, q)).2 +
            (-1 : ℂ) ^ ((e (true, q)).1 + (e (true, q)).2) *
              (QAnalogue.jacobiTerm a b (e (true, q)).1 *
                QAnalogue.jacobiTerm c d (e (true, q)).2))) = 0 := by
        have hz : ∀ q : ℤ × ℤ,
            (QAnalogue.jacobiTerm a b (e (true, q)).1 * QAnalogue.jacobiTerm c d (e (true, q)).2 +
              (-1 : ℂ) ^ ((e (true, q)).1 + (e (true, q)).2) *
                (QAnalogue.jacobiTerm a b (e (true, q)).1 *
                  QAnalogue.jacobiTerm c d (e (true, q)).2)) = 0 := by
          intro q
          have he1 : (e (true, q)).1 = q.1 + q.2 + 1 := rfl
          have he2 : (e (true, q)).2 = q.1 - q.2 := rfl
          have hpar : (-1 : ℂ) ^ ((e (true, q)).1 + (e (true, q)).2) = -1 := by
            rw [he1, he2, show q.1 + q.2 + 1 + (q.1 - q.2) = 2 * q.1 + 1 by ring,
              zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
              one_mul, zpow_one]
          rw [hpar]; ring
        rw [tsum_congr hz, tsum_zero]
      have heven : (∑' q : ℤ × ℤ,
          (QAnalogue.jacobiTerm a b (e (false, q)).1 * QAnalogue.jacobiTerm c d (e (false, q)).2 +
            (-1 : ℂ) ^ ((e (false, q)).1 + (e (false, q)).2) *
              (QAnalogue.jacobiTerm a b (e (false, q)).1 *
                QAnalogue.jacobiTerm c d (e (false, q)).2))) =
          2 * ∑' q : ℤ × ℤ, QAnalogue.jacobiTerm (a * c) (b * d) q.1 *
            QAnalogue.jacobiTerm (a * d) (b * c) q.2 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun q ↦ ?_
        have he1 : (e (false, q)).1 = q.1 + q.2 := rfl
        have he2 : (e (false, q)).2 = q.1 - q.2 := rfl
        have hpar : (-1 : ℂ) ^ ((e (false, q)).1 + (e (false, q)).2) = 1 := by
          rw [he1, he2, show q.1 + q.2 + (q.1 - q.2) = 2 * q.1 by ring, zpow_mul, zpow_two,
            neg_mul_neg, one_mul, one_zpow]
        rw [hpar, one_mul, ← two_mul, he1, he2,
          jacobiTerm_mul_jacobiTerm_of_eq ha hb hc hd heq]
      rw [hodd0, zero_add, heven, mul_assoc 2, ramanujanF_def, ramanujanF_def,
        tsum_mul_tsum_of_summable_norm (summable_norm_jacobiTerm hac)
          (summable_norm_jacobiTerm had)]

/-- Ramanujan's Entry 30(iv): for $\lVert ab \rVert < 1$,
$f(a,b) f(-a,-b) = f(-a^2, -b^2) \varphi(-ab)$. -/
theorem entry30_iv {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanF a b * ramanujanF (-a) (-b) =
      ramanujanF (-(a ^ 2)) (-(b ^ 2)) * phiC (-(a * b)) := by
  set q := a * b
  have hq : ‖q‖ < 1 := hab
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hprod1 : (-a) * (-b) = q := by ring
  have hprod2 : (-(a ^ 2)) * (-(b ^ 2)) = q ^ 2 := by ring
  have hprod3 : (-q) * (-q) = q ^ 2 := by ring
  rw [ramanujanF_eq_qPochhammerInf hab, ramanujanF_eq_qPochhammerInf (hprod1.symm ▸ hab),
    ramanujanF_eq_qPochhammerInf (hprod2.symm ▸ hq2), phiC_def,
    ramanujanF_eq_qPochhammerInf (hprod3.symm ▸ hq2), hprod1, hprod2, hprod3]
  simp only [neg_neg]
  have ha2 : TauCeti.qPochhammerInf (a ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (-a) q :=
    QCalculus.qPochhammerInf_sq_eq_mul_neg a hq
  have hb2 : TauCeti.qPochhammerInf (b ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (-b) q :=
    QCalculus.qPochhammerInf_sq_eq_mul_neg b hq
  have hqsplit : TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf q q :=
    QSeries.qPochhammerInf_odd_mul_even hq
  rw [ha2, hb2]
  calc (TauCeti.qPochhammerInf (-a) q * TauCeti.qPochhammerInf (-b) q *
          TauCeti.qPochhammerInf q q) *
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf q q)
      = (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (-a) q) *
          (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (-b) q) *
          (TauCeti.qPochhammerInf q q) ^ 2 := by ring
    _ = (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (-a) q) *
          (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (-b) q) *
          (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 := by
        rw [hqsplit]
    _ = _ := by ring

/-- Ramanujan's Entry 30(i): for $\lVert ab \rVert < 1$,
$f(a, ab^2) f(b, a^2 b) = f(a, b) \psi(ab)$. -/
theorem entry30_i {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanF a (a * b ^ 2) * ramanujanF b (a ^ 2 * b) =
      ramanujanF a b * psiC (a * b) := by
  set q := a * b
  have hq : ‖q‖ < 1 := hab
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hp1 : a * (a * b ^ 2) = q ^ 2 := by dsimp [q]; ring
  have hp2 : b * (a ^ 2 * b) = q ^ 2 := by dsimp [q]; ring
  have ha_ev : TauCeti.qPochhammerInf (-a) q =
      TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-a * q) (q ^ 2) :=
    QCalculus.qPochhammerInf_eq_mul_even_odd (-a) hq
  have hb_ev : TauCeti.qPochhammerInf (-b) q =
      TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-b * q) (q ^ 2) :=
    QCalculus.qPochhammerInf_eq_mul_even_odd (-b) hq
  have hba : -(a * b ^ 2) = -b * q := by dsimp [q]; ring
  have hab' : -(a ^ 2 * b) = -a * q := by dsimp [q]; ring
  have hpsi : TauCeti.qPochhammerInf q q * psiC q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
    rw [psiC_eq_tsum_nat hq, QSeries.tsum_pow_tri_eq_qPochhammerInf hq,
      ← QSeries.qPochhammerInf_odd_mul_even hq]
    have heuler : TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) q = 1 := by
      rw [QSeries.qPochhammerInf_eq_tprod q hq2, QSeries.qPochhammerInf_eq_tprod (-q) hq]
      have ht := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
      have h1 : (∏' n : ℕ, (1 - (-q) * q ^ n)) = ∏' n : ℕ, (1 + q ^ (n + 1)) :=
        tprod_congr fun n ↦ by rw [neg_mul, sub_neg_eq_add, pow_succ']
      have h2 : (∏' n : ℕ, (1 - q * (q ^ 2) ^ n)) = ∏' n : ℕ, (1 - q ^ (2 * n + 1)) :=
        tprod_congr fun n ↦ by rw [← pow_mul, mul_comm 2 n, ← pow_succ']
      rw [h1, h2, mul_comm]; exact ht
    calc (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
        = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) q) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by ring
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by rw [heuler, one_mul]
  rw [ramanujanF_eq_qPochhammerInf (hp1.symm ▸ hq2),
    ramanujanF_eq_qPochhammerInf (hp2.symm ▸ hq2),
    ramanujanF_eq_qPochhammerInf hab, hp1, hp2, hba, hab', ha_ev, hb_ev]
  calc (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-b * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-a * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
      = (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-a * q) (q ^ 2)) *
          (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-b * q) (q ^ 2)) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by ring
    _ = (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-a * q) (q ^ 2)) *
          (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-b * q) (q ^ 2)) *
          (TauCeti.qPochhammerInf q q * psiC q) := by rw [← hpsi]
    _ = _ := by ring

/-- Lemma 2.2: for $0 \le r < s$ and $0 < \lVert q \rVert < 1$, with
$m = \lfloor s/(s-r) \rfloor$, $l = m(s-r)-r$, $k = -m(s-r)+s$, and
$h = mr - m(m-1)(s-r)/2$, we have $f(q^{-r}, q^s) = q^{-h} f(q^l, q^k)$ and
$f(-q^{-r}, -q^s) = (-1)^m q^{-h} f(-q^l, -q^k)$. -/
theorem l3 {r s : ℕ} (hrs : r < s) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let m : ℤ := (s : ℤ) / ((s : ℤ) - (r : ℤ))
    let l : ℤ := m * ((s : ℤ) - r) - r
    let k : ℤ := -m * ((s : ℤ) - r) + s
    let h : ℤ := m * r - m * (m - 1) * ((s : ℤ) - r) / 2
    ramanujanF (q ^ (-(r : ℤ))) (q ^ (s : ℤ)) = q ^ (-h) * ramanujanF (q ^ l) (q ^ k) ∧
      ramanujanF (-q ^ (-(r : ℤ))) (-q ^ (s : ℤ)) =
        (-1 : ℂ) ^ m * q ^ (-h) * ramanujanF (-q ^ l) (-q ^ k) := by
  intro m l k h
  have hsum_neg : 0 < -(r : ℤ) + (s : ℤ) := by omega
  have hsum_pos : 0 < l + k := by
    dsimp [l, k]
    linarith [hsum_neg]
  have hab1 : ‖q ^ (-(r : ℤ)) * q ^ (s : ℤ)‖ < 1 := norm_zpow_mul_zpow_lt_one hq0 hq1 hsum_neg
  have hab2 : ‖q ^ l * q ^ k‖ < 1 := norm_zpow_mul_zpow_lt_one hq0 hq1 hsum_pos
  have hab1' : ‖-q ^ (-(r : ℤ)) * (-q ^ (s : ℤ))‖ < 1 := by
    rw [neg_mul_neg]; exact hab1
  have hab2' : ‖-q ^ l * (-q ^ k)‖ < 1 := by
    rw [neg_mul_neg]; exact hab2
  have hterm : ∀ n : ℤ,
      QAnalogue.jacobiTerm (q ^ (-(r : ℤ))) (q ^ (s : ℤ)) (m + n) =
        q ^ (-h) * QAnalogue.jacobiTerm (q ^ l) (q ^ k) n := by
    intro n
    rw [jacobiTerm_zpow_quad hq0, jacobiTerm_zpow_quad hq0, ← zpow_add₀ hq0]
    congr 1
    have hdm : 2 * h = 2 * m * r - m * (m - 1) * ((s : ℤ) - r) := by
      dsimp [h]
      have hm := int_mul_pred_div_two_ti m
      have hdiv : 2 * (m * (m - 1) * ((s : ℤ) - r) / 2) = m * (m - 1) * ((s : ℤ) - r) := by
        have ht' : m * (m - 1) * ((s : ℤ) - r) = 2 * ((m * (m - 1) / 2) * ((s : ℤ) - r)) := by
          calc m * (m - 1) * ((s : ℤ) - r)
              = (2 * (m * (m - 1) / 2)) * ((s : ℤ) - r) := by rw [hm]
            _ = 2 * ((m * (m - 1) / 2) * ((s : ℤ) - r)) := by ring
        rw [ht']; omega
      linear_combination -hdiv
    have hq1_e : 2 * (((-(r : ℤ) + s) * (m + n) ^ 2 + (-(r : ℤ) - s) * (m + n)) / 2) =
        (-(r : ℤ) + s) * (m + n) ^ 2 + (-(r : ℤ) - s) * (m + n) := by
      have hm := int_mul_succ_div_two_ti (m + n)
      have hd : (-(r : ℤ) + s) * (m + n) ^ 2 + (-(r : ℤ) - s) * (m + n) =
          2 * (((-(r : ℤ) + s) * ((m + n) * (m + n + 1) / 2)) - s * (m + n)) := by
        linear_combination -((-(r : ℤ) + s) * hm)
      omega
    have hq2_e : 2 * (((l + k) * n ^ 2 + (l - k) * n) / 2) = (l + k) * n ^ 2 + (l - k) * n := by
      have hn := int_mul_succ_div_two_ti n
      have hd : (l + k) * n ^ 2 + (l - k) * n = 2 * ((l + k) * (n * (n + 1) / 2) - k * n) := by
        linear_combination -(l + k) * hn
      omega
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    dsimp [l, k] at hq2_e ⊢
    linear_combination hq1_e + hdm - hq2_e
  constructor
  · have hs1 : HasSum (fun n : ℤ ↦ QAnalogue.jacobiTerm (q ^ (-(r : ℤ))) (q ^ (s : ℤ)) (m + n))
        (ramanujanF (q ^ (-(r : ℤ))) (q ^ (s : ℤ))) :=
      (Equiv.addLeft m).hasSum_iff.mpr (hasSum_ramanujanF hab1)
    have hs2 : HasSum (fun n : ℤ ↦ q ^ (-h) * QAnalogue.jacobiTerm (q ^ l) (q ^ k) n)
        (q ^ (-h) * ramanujanF (q ^ l) (q ^ k)) :=
      (hasSum_ramanujanF hab2).mul_left (q ^ (-h))
    exact hs1.unique (hs2.congr_fun fun n ↦ hterm n)
  · have hs1 : HasSum
        (fun n : ℤ ↦ QAnalogue.jacobiTerm (-q ^ (-(r : ℤ))) (-q ^ (s : ℤ)) (m + n))
        (ramanujanF (-q ^ (-(r : ℤ))) (-q ^ (s : ℤ))) :=
      (Equiv.addLeft m).hasSum_iff.mpr (hasSum_ramanujanF hab1')
    have hs2 : HasSum
        (fun n : ℤ ↦ (-1 : ℂ) ^ m * q ^ (-h) * QAnalogue.jacobiTerm (-q ^ l) (-q ^ k) n)
        ((-1 : ℂ) ^ m * q ^ (-h) * ramanujanF (-q ^ l) (-q ^ k)) :=
      (hasSum_ramanujanF hab2').mul_left ((-1 : ℂ) ^ m * q ^ (-h))
    refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
    rw [jacobiTerm_neg_neg, jacobiTerm_neg_neg, ← neg_one_zpow_natAbs_ti,
      ← neg_one_zpow_natAbs_ti, hterm n, zpow_add₀ (by norm_num)]; ring

/-- Ramanujan's Entry 31 (`\eqref{RamIden}`): for $n \ge 1$ and $a, b \ne 0$ with
$\lVert ab \rVert < 1$, letting $U_k = a^{k(k+1)/2} b^{k(k-1)/2}$ and
$V_k = a^{k(k-1)/2} b^{k(k+1)/2}$,
$f(U_1, V_1) = \sum_{r=0}^{n-1} U_r f(U_{n+r}/U_r, V_{n-r}/U_r)$. -/
theorem ramIden {n : ℕ} (hn : 0 < n) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a * b‖ < 1) :
    let U : ℤ → ℂ := QAnalogue.jacobiTerm a b
    let V : ℤ → ℂ := QAnalogue.jacobiTerm b a
    ramanujanF (U 1) (V 1) =
      ∑ r ∈ Finset.range n, U r * ramanujanF (U (n + r) / U r) (V (n - r) / U r) := by
  intro U V
  have hU1 : U 1 = a := by
    dsimp [U]; rw [show (1 : ℤ) = (1 : ℕ) by rfl, jacobiTerm_natCast]; simp
  have hV1 : V 1 = b := by
    dsimp [V]; rw [show (1 : ℤ) = (1 : ℕ) by rfl, jacobiTerm_natCast]; simp
  rw [hU1, hV1, ramanujanF_def]
  have : NeZero n := ⟨hn.ne'⟩
  have hsum := TauCeti.tsum_int_eq_sum_fin_tsum (hasSum_ramanujanF hab).summable n
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ramanujanF_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hU_exp : ∀ k : ℤ, U k = a ^ (k * (k + 1) / 2) * b ^ (k * (k - 1) / 2) := fun _ ↦
    jacobiTerm_eq_zpow_mul_zpow a b _
  have hV_exp : ∀ k : ℤ, V k = a ^ (k * (k - 1) / 2) * b ^ (k * (k + 1) / 2) := fun k ↦ by
    dsimp [V]; rw [jacobiTerm_eq_zpow_mul_zpow, mul_comm]
  have hA : U ((n : ℤ) + r) / U r =
      a ^ ((n : ℤ) * ((n : ℤ) + 1) / 2 + (n : ℤ) * r) *
        b ^ ((n : ℤ) * ((n : ℤ) - 1) / 2 + (n : ℤ) * r) := by
    rw [hU_exp, hU_exp, ← div_mul_div_comm, ← zpow_sub₀ ha, ← zpow_sub₀ hb]
    have h1 := int_mul_succ_div_two_ti ((n : ℤ) + r); have h2 := int_mul_succ_div_two_ti (r : ℤ)
    have h3 := int_mul_succ_div_two_ti (n : ℤ)
    have h4 := int_mul_pred_div_two_ti ((n : ℤ) + r); have h5 := int_mul_pred_div_two_ti (r : ℤ)
    have h6 := int_mul_pred_div_two_ti (n : ℤ)
    congr 2
    · apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      linear_combination h1 - h2 - h3
    · apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      linear_combination h4 - h5 - h6
  have hB : V ((n : ℤ) - r) / U r =
      a ^ ((n : ℤ) * ((n : ℤ) - 1) / 2 - (n : ℤ) * r) *
        b ^ ((n : ℤ) * ((n : ℤ) + 1) / 2 - (n : ℤ) * r) := by
    rw [hV_exp, hU_exp, ← div_mul_div_comm, ← zpow_sub₀ ha, ← zpow_sub₀ hb]
    have h1 := int_mul_pred_div_two_ti ((n : ℤ) - r); have h2 := int_mul_succ_div_two_ti (r : ℤ)
    have h3 := int_mul_pred_div_two_ti (n : ℤ)
    have h4 := int_mul_succ_div_two_ti ((n : ℤ) - r); have h5 := int_mul_pred_div_two_ti (r : ℤ)
    have h6 := int_mul_succ_div_two_ti (n : ℤ)
    congr 2
    · apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      linear_combination h1 - h2 - h3
    · apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      linear_combination h4 - h5 - h6
  change QAnalogue.jacobiTerm a b (m * (n : ℤ) + r) =
    U (r : ℤ) * QAnalogue.jacobiTerm (U ((n : ℤ) + r) / U (r : ℤ))
      (V ((n : ℤ) - r) / U (r : ℤ)) m
  conv_rhs =>
    rw [hA, hB, jacobiTerm_eq_zpow_mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_mul]
  rw [jacobiTerm_eq_zpow_mul_zpow a b (m * (n : ℤ) + r), hU_exp (r : ℤ)]
  have hrw : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
      a ^ x₁ * b ^ y₁ * (a ^ x₂ * b ^ y₂ * (a ^ x₃ * b ^ y₃)) =
        a ^ (x₁ + x₂ + x₃) * b ^ (y₁ + y₂ + y₃) := fun _ _ _ _ _ _ ↦ by
    rw [zpow_add₀ ha, zpow_add₀ ha, zpow_add₀ hb, zpow_add₀ hb]; ring
  rw [hrw]
  have hm1 := int_mul_succ_div_two_ti m; have hm2 := int_mul_pred_div_two_ti m
  have hn1 := int_mul_succ_div_two_ti (n : ℤ); have hn2 := int_mul_pred_div_two_ti (n : ℤ)
  have hr1 := int_mul_succ_div_two_ti (r : ℤ); have hr2 := int_mul_pred_div_two_ti (r : ℤ)
  have hk1 := int_mul_succ_div_two_ti (m * (n : ℤ) + r)
  have hk2 := int_mul_pred_div_two_ti (m * (n : ℤ) + r)
  congr 2
  · apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    have halg : 4 * ((m * (n : ℤ) + r) * (m * n + r + 1) / 2) =
        2 * (2 * ((m * n + r) * (m * n + r + 1) / 2)) := by ring
    have hrhs : 4 * ((r : ℤ) * (r + 1) / 2 +
          (n * (n + 1) / 2 + n * r) * (m * (m + 1) / 2) +
          (n * (n - 1) / 2 - n * r) * (m * (m - 1) / 2)) =
        2 * (2 * ((r : ℤ) * (r + 1) / 2)) +
          (2 * (n * (n + 1) / 2) + 2 * n * r) * (2 * (m * (m + 1) / 2)) +
          (2 * (n * (n - 1) / 2) - 2 * n * r) * (2 * (m * (m - 1) / 2)) := by ring
    rw [halg, hrhs, hk1, hr1, hn1, hn2, hm1, hm2]; ring
  · apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    have halg : 4 * ((m * (n : ℤ) + r) * (m * n + r - 1) / 2) =
        2 * (2 * ((m * n + r) * (m * n + r - 1) / 2)) := by ring
    have hrhs : 4 * ((r : ℤ) * (r - 1) / 2 +
          (n * (n - 1) / 2 + n * r) * (m * (m + 1) / 2) +
          (n * (n + 1) / 2 - n * r) * (m * (m - 1) / 2)) =
        2 * (2 * ((r : ℤ) * (r - 1) / 2)) +
          (2 * (n * (n - 1) / 2) + 2 * n * r) * (2 * (m * (m + 1) / 2)) +
          (2 * (n * (n + 1) / 2) - 2 * n * r) * (2 * (m * (m - 1) / 2)) := by ring
    rw [halg, hrhs, hk2, hr2, hn1, hn2, hm1, hm2]; ring

/-- Two-dissection of Ramanujan's general theta function (`\eqref{P2.10}`): for $a \ne 0$ and
$\lVert ab \rVert < 1$, $f(a, b) = f(a^3 b, a b^3) + a f(b/a, a^5 b^3)$. -/
theorem ramIden_two {a b : ℂ} (ha : a ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanF a b =
      ramanujanF (a ^ 3 * b) (a * b ^ 3) + a * ramanujanF (b / a) (a ^ 5 * b ^ 3) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have h := ramIden (n := 2) (by decide) ha hb hab
    dsimp only at h
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    have hU0 : QAnalogue.jacobiTerm a b 0 = 1 := jacobiTerm_zero a b
    have hU1 : QAnalogue.jacobiTerm a b 1 = a := by
      rw [show (1 : ℤ) = (1 : ℕ) by rfl, jacobiTerm_natCast]; simp
    have hU2 : QAnalogue.jacobiTerm a b 2 = a ^ 3 * b := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, jacobiTerm_natCast]; norm_num
    have hV2 : QAnalogue.jacobiTerm b a 2 = b ^ 3 * a := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, jacobiTerm_natCast]; norm_num
    have hU3 : QAnalogue.jacobiTerm a b 3 = a ^ 6 * b ^ 3 := by
      rw [show (3 : ℤ) = (3 : ℕ) by rfl, jacobiTerm_natCast]
    have hV1 : QAnalogue.jacobiTerm b a 1 = b := by
      rw [show (1 : ℤ) = (1 : ℕ) by rfl, jacobiTerm_natCast]; simp
    have h31 : QAnalogue.jacobiTerm a b 3 / a = a ^ 5 * b ^ 3 := by
      rw [hU3]; field_simp [ha]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, sub_zero] at h
    rw [show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl] at h
    simp only [hU0, hU1, hV1, hU2, hV2, div_one, one_mul, h31] at h
    rw [ramanujanF_comm (a ^ 5 * b ^ 3) (b / a), mul_comm (b ^ 3) a] at h
    exact h

/-- Two-dissection of $\varphi(q)$ (`\eqref{varphi=}`):
$\varphi(q) = \varphi(q^4) + 2 q \psi(q^8)$ for $\lVert q \rVert < 1$. -/
theorem phiC_two_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    phiC q = phiC (q ^ 4) + 2 * q * psiC (q ^ 8) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [phiC_def, psiC_def]
  · have hq2 : ‖q * q‖ < 1 := by
      rw [norm_mul, ← sq]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hq8 : ‖q ^ 8‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have h := ramIden_two hq0 hq2
    rw [← phiC_def, show q ^ 3 * q = q ^ 4 by ring, show q * q ^ 3 = q ^ 4 by ring,
      div_self hq0, show q ^ 5 * q ^ 3 = q ^ 8 by ring, ramanujanF_one_left hq8,
      ← phiC_def, ← psiC_def] at h
    linear_combination h

/-- Two-dissection of $\psi(q)$:
$\psi(q) = f(q^{10}, q^6) + q f(q^{14}, q^2)$ for $\lVert q \rVert < 1$. -/
theorem psiC_two_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    psiC q = ramanujanF (q ^ 10) (q ^ 6) + q * ramanujanF (q ^ 14) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [psiC_def]
  · have hq4 : ‖q * q ^ 3‖ < 1 := by
      rw [norm_mul, norm_pow, ← pow_succ']
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have h := ramIden_two hq0 hq4
    rw [← psiC_def, show q ^ 3 * q ^ 3 = q ^ 6 by ring, show q * (q ^ 3) ^ 3 = q ^ 10 by ring,
      show q ^ 3 / q = q ^ 2 by field_simp [hq0], show q ^ 5 * (q ^ 3) ^ 3 = q ^ 14 by ring,
      ramanujanF_comm (q ^ 6) (q ^ 10), ramanujanF_comm (q ^ 2) (q ^ 14)] at h
    exact h

/-- Two-dissection of $X(q)$ (`\eqref{X(q)=}`):
$X(q) = f(q^7, q^5) + q f(q^{11}, q)$ for $\lVert q \rVert < 1$. -/
theorem thetaXC_two_dissect {q : ℂ} (hq : ‖q‖ < 1) :
    thetaXC q = ramanujanF (q ^ 7) (q ^ 5) + q * ramanujanF (q ^ 11) q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [thetaXC_def]
  · have hq3 : ‖q * q ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow, ← pow_succ']
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have h := ramIden_two hq0 hq3
    rw [← thetaXC_def, show q ^ 3 * q ^ 2 = q ^ 5 by ring, show q * (q ^ 2) ^ 3 = q ^ 7 by ring,
      show q ^ 2 / q = q by field_simp [hq0], show q ^ 5 * (q ^ 2) ^ 3 = q ^ 11 by ring,
      ramanujanF_comm (q ^ 5) (q ^ 7), ramanujanF_comm q (q ^ 11)] at h
    exact h

end Papers.arxiv_2410_13555
