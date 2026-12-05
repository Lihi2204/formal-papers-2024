module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Projective
public import Papers.arxiv_2411_16379.PolynomialModule

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Faithfulness of $V_n(p^r)$ and Projectivity of the Steinberg Module $V_{p-1}(p)$

Formalization of the kernel/faithfulness classification for $V_n(p^r)$
(`LiftingRepresentations.tex`, line 332) and direct algebraic proof of projectivity of the
Steinberg module $V_{p-1}(p)$ over $\mathbb{F}_p \mathrm{SL}_2(p)$ (and hence $V_1(2)$ over
$\mathbb{F}_2 \mathrm{SL}_2(2)$, `LiftingRepresentations.tex`, lines 328, 489--490).

## Main declarations

- `Papers.arxiv_2411_16379.polyRep_injective_of_odd`,
  `Papers.arxiv_2411_16379.polyRepFp_injective_of_odd`,
  `Papers.arxiv_2411_16379.polyRepFp_injective_of_char_two`,
  `Papers.arxiv_2411_16379.polyRepFp_eq_id_iff_mem_center`: faithfulness for odd $n$ and
  characteristic $2$, and kernel $Z(\mathrm{SL}_2(p^r))$ for even $n \ge 2$.
- `Papers.arxiv_2411_16379.polyRepFp_projective_steinberg`: projectivity of $V_{p-1}(p)$ over
  $\mathbb{F}_p \mathrm{SL}_2(p)$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4, lines 328, 332, 489--490.
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix MvPolynomial

noncomputable section

section FaithfulnessAndProjectivity

private lemma polyRep_eq_id_diagonal {p r n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) {g : SL2 p r}
    (hg : polyRep p r n g = LinearMap.id) :
    ∃ a : (GaloisField p r)ˣ,
      (g : Matrix (Fin 2) (Fin 2) (GaloisField p r)) = !![a.1, 0; 0, (a⁻¹).1] ∧
      a.1 ^ n = 1 ∧ (2 ≤ n → a.1 ^ 2 = 1) := by
  have hg_inv : polyRep p r n g⁻¹ = LinearMap.id := by
    ext1 f; have := congrArg (polyRep p r n g⁻¹) (LinearMap.congr_fun hg f)
    simpa [← mul_apply_eq_comp, ← map_mul] using this.symm
  have he0 := congrArg (fun f : PolySpace p r n ↦ f.1)
    (LinearMap.congr_fun hg_inv (polyMonomial p r n 0))
  have hen := congrArg (fun f : PolySpace p r n ↦ f.1)
    (LinearMap.congr_fun hg_inv (polyMonomial p r n ⟨n, Nat.lt_succ_self n⟩))
  rw [LinearMap.id_apply, polyRep_apply_val, polyMonomial_val, map_mul, map_pow, map_pow,
    polyAlgHom_X_zero, polyAlgHom_X_one, inv_inv] at he0 hen
  simp only [Fin.val_zero, tsub_zero, pow_zero, mul_one, Nat.sub_self, one_mul,
    MvPolynomial.smul_eq_C_mul] at he0 hen
  have hb0 : g.1 0 1 = 0 := by
    have hev := congrArg (MvPolynomial.eval ![0, 1]) he0
    simp only [map_pow, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one] at hev
    rw [zero_pow (Nat.ne_zero_of_lt hn)] at hev; exact eq_zero_of_pow_eq_zero hev
  have hc0 : g.1 1 0 = 0 := by
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hen
    simp only [map_pow, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at hev
    rw [zero_pow (Nat.ne_zero_of_lt hn)] at hev; exact eq_zero_of_pow_eq_zero hev
  have had : g.1 0 0 * g.1 1 1 = 1 := by
    have hdet := g.2; rw [Matrix.det_fin_two, hb0, hc0, zero_mul, sub_zero] at hdet; exact hdet
  let a : (GaloisField p r)ˣ := ⟨g.1 0 0, g.1 1 1, had, (mul_comm (g.1 0 0) (g.1 1 1)).symm ▸ had⟩
  have han : a.1 ^ n = 1 := by
    have hev := congrArg (MvPolynomial.eval ![1, 0]) he0; simpa [a, hb0] using hev
  refine ⟨a, ?_, han, fun hn2 ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [a, hb0, hc0]
  · have he1 := congrArg (fun f : PolySpace p r n ↦ f.1)
      (LinearMap.congr_fun hg_inv (polyMonomial p r n ⟨1, by omega⟩))
    rw [LinearMap.id_apply, polyRep_apply_val, polyMonomial_val, map_mul, map_pow, map_pow,
      polyAlgHom_X_zero, polyAlgHom_X_one, inv_inv] at he1
    have hev := congrArg (MvPolynomial.eval ![1, 1]) he1
    simp only [map_mul, map_pow, map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hb0, hc0, zero_add,
      add_zero, mul_one, one_pow, pow_one] at hev
    have hmul : a.1 ^ (n - 1) * a.1⁻¹ = 1 := by
      rw [← Units.val_inv_eq_inv_val]; simpa [a] using hev
    have h1 : a.1 ^ (n - 1) * a.1 = a.1 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    calc a.1 ^ 2 = a.1 * (a.1 ^ (n - 1) * a.1⁻¹) * a.1 := by rw [hmul, mul_one, pow_two]
      _ = (a.1 ^ (n - 1) * a.1) * (a.1 * a.1⁻¹) := by ring
      _ = 1 := by rw [h1, han, mul_inv_cancel₀ a.ne_zero, mul_one]

/-- $V_n(p^r)$ is a faithful $\mathbb{F}_{p^r}\mathrm{SL}_2(p^r)$-module when $n$ is odd. -/
theorem polyRep_injective_of_odd (p r n : ℕ) [Fact p.Prime] (hn : Odd n) :
    Function.Injective (polyRep p r n) := by
  rw [injective_iff_map_eq_one]; intro g hg; obtain ⟨m, rfl⟩ := hn
  obtain ⟨a, hg_mat, han, ha2⟩ := polyRep_eq_id_diagonal (Nat.succ_pos _) hg
  have ha1 : a.1 = 1 := by
    rcases eq_or_ne m 0 with rfl | hm; · simpa using han
    have hsq : a.1 ^ 2 = 1 := ha2 (by omega)
    calc a.1 = (a.1 ^ 2) ^ m * a.1 := by rw [hsq, one_pow, one_mul]
      _ = a.1 ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ]
      _ = 1 := han
  ext i j; rw [hg_mat]; fin_cases i <;> fin_cases j <;> simp [ha1]

/-- $V_n(p^r)$ is a faithful $\mathbb{F}_p\mathrm{SL}_2(p^r)$-module when $n$ is odd
(`LiftingRepresentations.tex`, line 332). -/
theorem polyRepFp_injective_of_odd (p r n : ℕ) [Fact p.Prime] (hn : Odd n) :
    Function.Injective (polyRepFp p r n) := by
  intro g₁ g₂ h; apply polyRep_injective_of_odd p r n hn
  ext1 f; exact (polyRepFp_apply p r n g₁ f).symm.trans
    ((LinearMap.congr_fun h f).trans (polyRepFp_apply p r n g₂ f))

/-- $V_n(2^r)$ is a faithful $\mathbb{F}_2\mathrm{SL}_2(2^r)$-module for every $n \ge 1$. -/
theorem polyRepFp_injective_of_char_two (r n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (polyRepFp 2 r n) := by
  rw [injective_iff_map_eq_one]; intro g hg
  have hg' : polyRep 2 r n g = LinearMap.id := by
    ext1 f; exact (polyRepFp_apply 2 r n g f).symm.trans (LinearMap.congr_fun hg f)
  obtain ⟨a, hg_mat, han, ha2⟩ := polyRep_eq_id_diagonal hn hg'
  have ha1 : a.1 = 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2; · simpa using han
    have h2 : (2 : GaloisField 2 r) = 0 := CharP.cast_eq_zero (GaloisField 2 r) 2
    have hsq : (a.1 - 1) ^ 2 = 0 := by
      calc (a.1 - 1) ^ 2 = a.1 ^ 2 - 2 * a.1 + 1 := by ring
        _ = 1 + 1 := by rw [ha2 hn2, h2, zero_mul, sub_zero]
        _ = 0 := by rw [← two_mul, mul_one, h2]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  ext i j; rw [hg_mat]; fin_cases i <;> fin_cases j <;> simp [ha1]

/-- For even $n \ge 2$, the kernel of $V_n(p^r)$ is $Z(\mathrm{SL}_2(p^r))$
(`LiftingRepresentations.tex`, line 332). -/
theorem polyRepFp_eq_id_iff_mem_center (p r n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (heven : Even n)
    (g : SL2 p r) :
    polyRepFp p r n g = LinearMap.id ↔ g ∈ Subgroup.center (SL2 p r) := by
  constructor
  · intro hg
    have hg' : polyRep p r n g = LinearMap.id := by
      ext1 f; exact (polyRepFp_apply p r n g f).symm.trans (LinearMap.congr_fun hg f)
    obtain ⟨a, hg_mat, _, ha2⟩ := polyRep_eq_id_diagonal (by omega) hg'
    have hainv : (a⁻¹).1 = a.1 := by
      rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ha2 hn)
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨a.1, by simpa using ha2 hn, ?_⟩
    ext i j; rw [hg_mat]; fin_cases i <;> fin_cases j <;> simp [hainv]
  · intro hg
    rw [Matrix.SpecialLinearGroup.mem_center_iff] at hg; obtain ⟨c, hc, hmat⟩ := hg
    have hc2 : c ^ 2 = 1 := by simpa using hc
    have hginv : (g⁻¹ : SL2 p r) = g := by
      apply Subtype.ext; rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; ext i j
      have h00 : g.1 0 0 = c := by simpa using congrFun (congrFun hmat.symm 0) 0
      have h01 : g.1 0 1 = 0 := by simpa using congrFun (congrFun hmat.symm 0) 1
      have h10 : g.1 1 0 = 0 := by simpa using congrFun (congrFun hmat.symm 1) 0
      have h11 : g.1 1 1 = c := by simpa using congrFun (congrFun hmat.symm 1) 1
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    have hcn : c ^ n = 1 := by obtain ⟨m, rfl⟩ := heven; rw [← two_mul, pow_mul, hc2, one_pow]
    have hmon : ∀ k : Fin (n + 1),
        polyRep p r n g (polyMonomial p r n k) = polyMonomial p r n k := by
      intro k; apply Subtype.ext; rw [polyRep_apply_val, polyMonomial_val, map_mul, map_pow,
        map_pow, polyAlgHom_X_zero, polyAlgHom_X_one, hginv, ← hmat]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_smul, add_zero, zero_add, MvPolynomial.smul_eq_C_mul, mul_pow, ← MvPolynomial.C_pow]
      rw [mul_mul_mul_comm, ← MvPolynomial.C_mul, ← pow_add,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2), hcn, map_one, one_mul]
    ext1 f; have hrep := polySpace_sum_repr p r n f
    rw [polyRepFp_apply, LinearMap.id_apply]
    conv_lhs => rw [hrep, map_sum]; simp only [map_smul, hmon]
    exact hrep.symm

private lemma zmod_choose_prime_sub_one (p i : ℕ) [hp : Fact p.Prime] (hi : i < p) :
    (Nat.choose (p - 1) i : ZMod p) = (-1 : ZMod p) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpas := Nat.choose_succ_succ (p - 1) i
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos] at hpas
    have h0 : (Nat.choose p (i + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero i) hi)
    have hsum : (Nat.choose (p - 1) i : ZMod p) + (Nat.choose (p - 1) (i + 1) : ZMod p) = 0 := by
      exact_mod_cast hpas ▸ h0
    rw [ih (Nat.lt_of_succ_lt hi)] at hsum
    rw [pow_succ', eq_neg_of_add_eq_zero_right hsum]; ring

private lemma zmod_neg_one_pow_prime_sub_one (p : ℕ) [hp : Fact p.Prime] :
    (-1 : ZMod p) ^ (p - 1) = 1 := by
  rcases hp.out.eq_two_or_odd with hp2 | hp_odd
  · rw [show p - 1 = 1 by omega, pow_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two,
      ← Nat.cast_two, ← hp2, ZMod.natCast_self]
  · rw [show p - 1 = 2 * (p / 2) by omega, pow_mul]; norm_num

private lemma card_sl2_quot_zpowers_alphaSL (p : ℕ) [hp : Fact p.Prime] :
    ((Nat.card (SL2 p 1 ⧸ Subgroup.zpowers (alphaSL p 1)) : ℕ) : ZMod p) = -1 := by
  classical
  let G := SL2 p 1; let F := GaloisField p 1; let S := Subgroup.zpowers (alphaSL p 1)
  have : Fintype F := Fintype.ofFinite F; have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ S) := Fintype.ofFinite (G ⧸ S)
  let eF := GaloisField.equivZmodP p
  have halg : ∀ y : F, algebraMap (ZMod p) F (eF y) = y := fun y ↦ eF.injective (eF.commutes (eF y))
  let eS : Fin p ≃ S := (finCongr (orderOf_alphaSL p 1).symm).trans
    (finEquivZPowers (orderOf_pos_iff.mp (by rw [orderOf_alphaSL]; exact hp.out.pos)))
  have heS_val : ∀ k : Fin p, (eS k : G) = alphaSL p 1 ^ k.1 := fun k ↦ by
    dsimp [eS]; rw [finEquivZPowers_apply, finCongr_apply_coe]
  let col1 : G → {v : Fin 2 → F // v ≠ 0} := fun g ↦
    ⟨![g.1 0 1, g.1 1 1], fun h ↦ by
      have h0 : g.1 0 1 = 0 := congrFun h 0; have h1 : g.1 1 1 = 0 := congrFun h 1
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact g.2
      simp [h0, h1] at hdet⟩
  let qCol : G ⧸ S → {v : Fin 2 → F // v ≠ 0} := Quotient.lift col1 fun g₁ g₂ hrel ↦ by
    obtain ⟨k, hk⟩ := eS.surjective ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
    have hmul : g₂ = g₁ * alphaSL p 1 ^ k.1 :=
      eq_mul_of_inv_mul_eq (heS_val k ▸ congrArg Subtype.val hk).symm
    ext i; rw [hmul]
    have hpow := alphaSL_pow_coe p 1 k.1
    fin_cases i <;> simp [col1, Matrix.SpecialLinearGroup.coe_mul, hpow,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hbij : Function.Bijective qCol := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · rcases QuotientGroup.mk_surjective q₁ with ⟨g₁, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨g₂, rfl⟩
      apply QuotientGroup.eq.mpr
      have h01 : g₁.1 0 1 = g₂.1 0 1 := congrArg (fun v ↦ v.1 0) hq
      have h11 : g₁.1 1 1 = g₂.1 1 1 := congrArg (fun v ↦ v.1 1) hq
      have hd1 : g₁.1 0 0 * g₁.1 1 1 - g₁.1 0 1 * g₁.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact g₁.2
      have hd2 : g₂.1 0 0 * g₂.1 1 1 - g₂.1 0 1 * g₂.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact g₂.2
      have hg1inv : (g₁⁻¹).1 = !![g₁.1 1 1, -g₁.1 0 1; -g₁.1 1 0, g₁.1 0 0] := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
      let m : ZMod p := eF ((g₁⁻¹ * g₂).1 1 0)
      have hmF : (m.val : F) = (g₁⁻¹ * g₂).1 1 0 := by
        have h1 : (m.val : F) = algebraMap (ZMod p) F m := by
          rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val]
        rw [h1]; exact halg _
      have heqm : (g₁⁻¹ * g₂ : SL2 p 1) = alphaSL p 1 ^ m.val := by
        apply Subtype.ext; ext i j
        rw [alphaSL_pow_coe, hmF]
        have hmul_entry : ∀ a b : Fin 2, (g₁⁻¹ * g₂).1 a b =
            (g₁⁻¹).1 a 0 * g₂.1 0 b + (g₁⁻¹).1 a 1 * g₂.1 1 b := fun a b ↦ by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j
        · rw [hmul_entry, hg1inv]
          change g₁.1 1 1 * g₂.1 0 0 + (-g₁.1 0 1) * g₂.1 1 0 = 1
          rw [h01, h11]; linear_combination hd2
        · rw [hmul_entry, hg1inv]
          change g₁.1 1 1 * g₂.1 0 1 + (-g₁.1 0 1) * g₂.1 1 1 = 0
          rw [← h01, ← h11]; ring
        · rfl
        · rw [hmul_entry, hg1inv]
          change (-g₁.1 1 0) * g₂.1 0 1 + g₁.1 0 0 * g₂.1 1 1 = 1
          rw [← h01, ← h11]; linear_combination hd1
      exact Subgroup.mem_zpowers_iff.mpr ⟨(m.val : ℤ), by rw [zpow_natCast]; exact heqm.symm⟩
    · by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
        refine ⟨QuotientGroup.mk ⟨!![(v 1)⁻¹, 0; 0, v 1],
          by simp [Matrix.det_fin_two_of, inv_mul_cancel₀ hv1]⟩, ?_⟩
        ext i; change (col1 _).1 i = v i; fin_cases i <;> simp [col1, hv0]
      · refine ⟨QuotientGroup.mk ⟨!![0, v 0; -(v 0)⁻¹, v 1],
          by simp [Matrix.det_fin_two_of, mul_inv_cancel₀ hv0]⟩, ?_⟩
        ext i; change (col1 _).1 i = v i; fin_cases i <;> simp [col1]
  have hcard_eq : Nat.card (G ⧸ S) = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective hbij, Fintype.card_subtype_compl,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card,
      GaloisField.card p 1 one_ne_zero, Fintype.card_unique]; norm_num
  rw [hcard_eq, Nat.cast_sub (Nat.one_le_pow 2 p hp.out.pos), pow_two, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_sub, Nat.cast_one]

/-- Projectivity of the Steinberg module $V_{p-1}(p)$ as an $\mathbb{F}_p\mathrm{SL}_2(p)$-module
(`LiftingRepresentations.tex`, lines 328, 489--490). -/
theorem polyRepFp_projective_steinberg (p : ℕ) [hp : Fact p.Prime] :
    Module.Projective (MonoidAlgebra (ZMod p) (SL2 p 1))
      (polyRepFp p 1 (p - 1)).asModule := by
  classical
  let G := SL2 p 1; let F := GaloisField p 1; let P := (polyRepFp p 1 (p - 1)).asModule
  have : Fintype F := Fintype.ofFinite F; have : Fintype G := Fintype.ofFinite G
  let eF : F ≃ₐ[ZMod p] ZMod p := GaloisField.equivZmodP p
  let eP : P ≃ₗ[ZMod p] PolySpace p 1 (p - 1) := (polyRepFp p 1 (p - 1)).asModuleEquiv
  have halg : ∀ y : F, algebraMap (ZMod p) F (eF y) = y := fun y ↦ eF.injective (eF.commutes (eF y))
  let c : PolySpace p 1 (p - 1) →ₗ[ZMod p] ZMod p :=
    { toFun := fun f ↦ eF (MvPolynomial.eval ![1, 0] f.1)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, ← algebraMap_smul F r f, SetLike.val_smul,
          MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, AlgEquiv.commutes, smul_eq_mul]
        rfl }
  let i₀_lin : P →ₗ[ZMod p] MonoidAlgebra (ZMod p) G :=
    { toFun := fun v ↦ ∑ g : G, MonoidAlgebra.single g (c (polyRep p 1 (p - 1) g⁻¹ (eP v)))
      map_add' := fun _ _ ↦ by simp only [map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.map_smul_of_tower, Finset.smul_sum,
          MonoidAlgebra.smul_single, smul_eq_mul] }
  let i₀ : P →ₗ[MonoidAlgebra (ZMod p) G] MonoidAlgebra (ZMod p) G :=
    MonoidAlgebra.equivariantOfLinearOfComm i₀_lin fun h v ↦ by
      have hev : eP (MonoidAlgebra.single h (1 : ZMod p) • v) = polyRep p 1 (p - 1) h (eP v) := by
        have h1 := Representation.asModuleEquiv_symm_map_rho (polyRepFp p 1 (p - 1)) h (eP v)
        rw [MonoidAlgebra.of_apply, eP.symm_apply_apply] at h1
        have h2 := congrArg eP h1
        rw [eP.apply_symm_apply, polyRepFp_apply] at h2; exact h2.symm
      change (∑ g : G, MonoidAlgebra.single g
          (c (polyRep p 1 (p - 1) g⁻¹ (eP (MonoidAlgebra.single h (1 : ZMod p) • v))))) =
        MonoidAlgebra.single h (1 : ZMod p) *
          ∑ g : G, MonoidAlgebra.single g (c (polyRep p 1 (p - 1) g⁻¹ (eP v)))
      rw [hev, Finset.mul_sum]; simp_rw [MonoidAlgebra.single_mul_single, one_mul]
      refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_).symm
      simp [_root_.mul_inv_rev]
  let w : PolySpace p 1 (p - 1) :=
    polyMonomial p 1 (p - 1) ⟨p - 1, Nat.lt_succ_self (p - 1)⟩ - polyMonomial p 1 (p - 1) 0
  let r₀ : MonoidAlgebra (ZMod p) G →ₗ[MonoidAlgebra (ZMod p) G] P :=
    { toFun := fun a ↦ a • eP.symm w
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ mul_smul _ _ _ }
  refine Module.Projective.of_split i₀ r₀ ?_
  let S : Subgroup G := Subgroup.zpowers (alphaSL p 1)
  have hord := orderOf_alphaSL p 1
  let eS : Fin p ≃ S := (finCongr hord.symm).trans
    (finEquivZPowers (orderOf_pos_iff.mp (by rw [hord]; exact hp.out.pos)))
  have heS_val : ∀ k : Fin p, (eS k : G) = alphaSL p 1 ^ k.1 := fun k ↦ by
    dsimp [eS]; rw [finEquivZPowers_apply, finCongr_apply_coe]
  have hsylow_mon : ∀ k : Fin (p - 1 + 1),
      ∑ s : S, c (polyRep p 1 (p - 1) s.1⁻¹ (polyMonomial p 1 (p - 1) k)) •
        polyRep p 1 (p - 1) s.1 w = - polyMonomial p 1 (p - 1) k := by
    intro k
    refine (Fintype.sum_equiv eS.symm _
      (fun j : Fin p ↦ c (polyRep p 1 (p - 1) (alphaSL p 1 ^ j.1)⁻¹ (polyMonomial p 1 (p - 1) k)) •
        polyRep p 1 (p - 1) (alphaSL p 1 ^ j.1) w) fun s ↦ ?_).trans ?_
    · have hs : (s : G) = alphaSL p 1 ^ (eS.symm s).1 :=
        (congrArg Subtype.val (eS.apply_symm_apply s)).symm.trans (heS_val (eS.symm s))
      rw [hs]
    · refine (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _
        (fun m : ZMod p ↦ m ^ k.1 • ∑ i : Fin (p - 1 + 1),
          ((-1 : ZMod p) ^ i.1 * (-m) ^ (p - 1 - i.1) - if i = 0 then 1 else 0) •
            polyMonomial p 1 (p - 1) i)
        fun j ↦ ?_).trans ?_
      · let m : ZMod p := (ZMod.finEquiv p) j
        have hmj : j.1 = m.val := by
          rcases Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero with ⟨q, hq⟩; subst hq; rfl
        rw [hmj]
        have hm_alg : (m.val : F) = eF.symm m := by
          rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val]
          exact (eF.symm.commutes m).symm
        have hsm : ((alphaSL p 1 ^ m.val : G) : Matrix (Fin 2) (Fin 2) F) =
            !![1, 0; eF.symm m, 1] := by
          rw [alphaSL_pow_coe, hm_alg]
        have hsminv : (((alphaSL p 1 ^ m.val : G)⁻¹ : G) : Matrix (Fin 2) (Fin 2) F) =
            !![1, 0; -eF.symm m, 1] := by
          ext a b; rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
          fin_cases a <;> fin_cases b <;> simp [hsm]
        have hc_val : c (polyRep p 1 (p - 1) (alphaSL p 1 ^ m.val)⁻¹
            (polyMonomial p 1 (p - 1) k)) = m ^ k.1 := by
          simp [c, polyRep_apply_val, polyMonomial_val, polyAlgHom_X_zero, polyAlgHom_X_one,
            hsm, eF]
        have h0 : polyRep p 1 (p - 1) (alphaSL p 1 ^ m.val) (polyMonomial p 1 (p - 1) 0) =
            polyMonomial p 1 (p - 1) 0 := by
          apply Subtype.ext; rw [polyRep_apply_val, polyMonomial_val]
          simp [polyAlgHom_X_zero, hsminv]
        have hp1 : polyRep p 1 (p - 1) (alphaSL p 1 ^ m.val)
            (polyMonomial p 1 (p - 1) ⟨p - 1, Nat.lt_succ_self _⟩) =
            ∑ i : Fin (p - 1 + 1),
              ((-1 : ZMod p) ^ i.1 * (-m) ^ (p - 1 - i.1)) • polyMonomial p 1 (p - 1) i := by
          have hL : (alphaSL p 1 ^ m.val : G) = (sl2L p 1 (-eF.symm m))⁻¹ := by
            apply Subtype.ext; rw [sl2L_inv, neg_neg, sl2L_coe, hsm]
          rw [hL, polyRep_sl2L_inv_monomial]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hip : i.1 < p := by have := i.isLt; omega
          rw [← algebraMap_smul F ((-1 : ZMod p) ^ i.1 * (-m) ^ (p - 1 - i.1))]; congr 1
          have hm_eq : eF.symm m = algebraMap (ZMod p) F m := eF.symm.commutes m
          rw [← map_natCast (algebraMap (ZMod p) F), zmod_choose_prime_sub_one p i.1 hip, hm_eq]
          simp only [map_mul, map_pow, map_neg]
        rw [hc_val]; simp only [w, map_sub, h0, hp1, sub_smul, Finset.sum_sub_distrib, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
      · simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        trans ∑ i : Fin (p - 1 + 1), (if i = k then (-1 : ZMod p) else 0) •
            polyMonomial p 1 (p - 1) i
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
          by_cases hi0 : i = 0
          · subst hi0
            have hpow : ∀ m : ZMod p, (-m) ^ (p - 1) = m ^ (p - 1) := fun m ↦ by
              rw [neg_eq_neg_one_mul, mul_pow, zmod_neg_one_pow_prime_sub_one, one_mul]
            have hterm : ∀ m : ZMod p, m ^ k.1 * ((-1 : ZMod p) ^ 0 * (-m) ^ (p - 1 - 0) - 1) =
                if m = 0 then (-1 : ZMod p) * 0 ^ k.1 else 0 := fun m ↦ by
              rw [pow_zero, one_mul, Nat.sub_zero, hpow]
              by_cases hm0 : m = 0
              · subst hm0; have hp2 := hp.out.two_le
                rw [zero_pow (by omega : p - 1 ≠ 0)]; simp [mul_comm]
              · rw [ZMod.pow_card_sub_one_eq_one hm0, sub_self, mul_zero]
                simp only [hm0, ↓reduceIte]
            simp only [↓reduceIte, Fin.val_zero]
            rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp [zero_pow (fun h ↦ hk0 (Fin.ext h)), hk0, eq_comm]
          · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            have hneg : ∀ m : ZMod p,
                (-1 : ZMod p) ^ i.1 * (-m) ^ (p - 1 - i.1) = m ^ (p - 1 - i.1) := fun m ↦ by
              rw [neg_eq_neg_one_mul m, mul_pow, ← mul_assoc, ← pow_add,
                show i.1 + (p - 1 - i.1) = p - 1 by have := i.isLt; omega,
                zmod_neg_one_pow_prime_sub_one, one_mul]
            simp only [hi0, ↓reduceIte, sub_zero]
            rw [Finset.sum_congr rfl fun m _ ↦ by rw [hneg, ← pow_add]]
            by_cases hik : i = k
            · subst hik
              simp only [↓reduceIte]
              rw [show i.1 + (p - 1 - i.1) = p - 1 by have := i.isLt; omega]
              have hnz : ∀ m : ZMod p, m ^ (p - 1) = if m = 0 then 0 else 1 := fun m ↦ by
                by_cases hm0 : m = 0
                · subst hm0; have hp2 := hp.out.two_le
                  rw [zero_pow (by omega : p - 1 ≠ 0)]; simp
                · rw [ZMod.pow_card_sub_one_eq_one hm0]; simp [hm0]
              simp_rw [hnz, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
                nsmul_eq_mul, mul_one, Finset.filter_ne',
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
                Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
            · simp only [hik, ↓reduceIte]
              rcases lt_or_gt_of_ne hik with hik_lt | hik_gt
              · have hik' : i.1 < k.1 := hik_lt
                have hki : 1 ≤ k.1 - i.1 := by omega
                have hred : ∀ m : ZMod p, m ^ (k.1 + (p - 1 - i.1)) = m ^ (k.1 - i.1) := fun m ↦ by
                  rw [show k.1 + (p - 1 - i.1) = (p - 1) + (k.1 - i.1) by have := k.isLt; omega,
                    pow_add]
                  by_cases hm0 : m = 0
                  · subst hm0; have hp2 := hp.out.two_le
                    rw [zero_pow (by omega), zero_mul, zero_pow (Nat.ne_zero_of_lt hki)]
                  · rw [ZMod.pow_card_sub_one_eq_one hm0, one_mul]
                simp_rw [hred]
                exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) _
                  (by rw [ZMod.card]; have := k.isLt; omega)
              · have hik' : k.1 < i.1 := hik_gt
                rw [add_comm]
                exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) _
                  (by rw [ZMod.card]; have := i.isLt; omega)
        · simp
  have hsylow : ∀ x : PolySpace p 1 (p - 1),
      ∑ s : S, c (polyRep p 1 (p - 1) s.1⁻¹ x) • polyRep p 1 (p - 1) s.1 w = -x := by
    intro x
    have hx : x = ∑ k : Fin (p - 1 + 1),
        eF ((polyMonomialBasis p 1 (p - 1)).repr x k) • polyMonomial p 1 (p - 1) k := by
      conv_lhs => rw [polySpace_sum_repr p 1 (p - 1) x]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← algebraMap_smul F (eF _), halg]
    conv_lhs => rw [hx]; simp only [map_sum, LinearMap.map_smul_of_tower, map_smul, Finset.smul_sum]
    simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
    trans ∑ k : Fin (p - 1 + 1),
        -(eF ((polyMonomialBasis p 1 (p - 1)).repr x k) • polyMonomial p 1 (p - 1) k)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [smul_eq_mul, mul_smul, ← Finset.smul_sum, hsylow_mon, smul_neg]
    · rw [Finset.sum_neg_distrib]; exact congrArg Neg.neg hx.symm
  ext1 v; apply eP.injective; rw [LinearMap.comp_apply, LinearMap.id_apply]
  have hsum_eval : eP (r₀ (i₀ v)) =
      ∑ g : G, c (polyRep p 1 (p - 1) g⁻¹ (eP v)) • polyRep p 1 (p - 1) g w := by
    change eP ((∑ g : G, MonoidAlgebra.single g (c (polyRep p 1 (p - 1) g⁻¹ (eP v)))) •
      eP.symm w) = _
    rw [Finset.sum_smul, map_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hsg : MonoidAlgebra.single g (c (polyRep p 1 (p - 1) g⁻¹ (eP v))) • eP.symm w =
        c (polyRep p 1 (p - 1) g⁻¹ (eP v)) • (MonoidAlgebra.of (ZMod p) G g • eP.symm w) := by
      rw [← smul_assoc, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsg, map_smul, ← Representation.asModuleEquiv_symm_map_rho, eP.apply_symm_apply,
      polyRepFp_apply]
  rw [hsum_eval]; let u := eP v
  have hfact : (∑ g : G, c (polyRep p 1 (p - 1) g⁻¹ u) • polyRep p 1 (p - 1) g w) =
      ∑ q : G ⧸ S, ∑ s : S,
        c (polyRep p 1 (p - 1) (q.out * s.1)⁻¹ u) • polyRep p 1 (p - 1) (q.out * s.1) w := by
    refine (Fintype.sum_equiv Subgroup.groupEquivQuotientProdSubgroup.symm
      (fun x : (G ⧸ S) × S ↦ c (polyRep p 1 (p - 1) (x.1.out * x.2.1)⁻¹ u) •
        polyRep p 1 (p - 1) (x.1.out * x.2.1) w) _ fun x ↦ ?_).symm.trans
      (Fintype.sum_prod_type _)
    · rcases x with ⟨q, s⟩; rw [Subgroup.groupEquivQuotientProdSubgroup_symm_apply]
  have hcoset : ∀ q : G ⧸ S,
      (∑ s : S, c (polyRep p 1 (p - 1) (q.out * s.1)⁻¹ u) • polyRep p 1 (p - 1) (q.out * s.1) w) =
        -u := fun q ↦ by
    have hterm : ∀ s : S,
        c (polyRep p 1 (p - 1) (q.out * s.1)⁻¹ u) • polyRep p 1 (p - 1) (q.out * s.1) w =
          polyRepFp p 1 (p - 1) q.out
            (c (polyRep p 1 (p - 1) s.1⁻¹ (polyRep p 1 (p - 1) q.out⁻¹ u)) •
              polyRep p 1 (p - 1) s.1 w) := fun s ↦ by
      rw [map_smul, polyRepFp_apply, _root_.mul_inv_rev, map_mul, map_mul,
        mul_apply_eq_comp, mul_apply_eq_comp]
    simp_rw [hterm, ← map_sum, hsylow, map_neg, polyRepFp_apply]
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  have hcard_q : ((Fintype.card (G ⧸ S) : ℕ) : ZMod p) = -1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_sl2_quot_zpowers_alphaSL p
  rw [hfact]; simp_rw [hcoset, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (ZMod p), hcard_q, neg_smul, one_smul, neg_neg]; rfl

end FaithfulnessAndProjectivity

end

end Papers.arxiv_2411_16379
