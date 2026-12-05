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

public import PaperLib.NumberTheory.Padics.MoritaProduct
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2411_16379.BlockAnalysis

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Sylow $p$-Subgroups of $\mathrm{SL}_2(p^r)$ and Lifting Helpers

Proves that the lower-triangular unipotent subgroup $S$ of $\mathrm{SL}_2(p^r)$ is a trivial
intersection (TI) Sylow $p$-subgroup with normalizer $B = N_{\mathrm{SL}_2(p^r)}(S)$ equal to
the lower-triangular Borel subgroup, and provides Teichmüller unit lifts and direct-product
$\mathbb{Z}_p$-lattice lifting.

## Main declarations

- `Papers.arxiv_2411_16379.unipotentSubgroup`, `Papers.arxiv_2411_16379.borelSL`,
  `Papers.arxiv_2411_16379.unipotentSylow`,
  `Papers.arxiv_2411_16379.normalizer_unipotentSubgroup`,
  `Papers.arxiv_2411_16379.unipotentSylow_ti`: Sylow $p$-subgroup of $\mathrm{SL}_2(p^r)$, its
  Borel normalizer, and the TI property.
- `Papers.arxiv_2411_16379.zmodTeichmuller`, `Papers.arxiv_2411_16379.liftsToPadicInt_prod`:
  Teichmüller unit lift and direct-product lattice lifting.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4, line 337 (`\label{CorGreen}`
  applied to $S \le B \le \mathrm{SL}_2(p^r)$).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix

section SL2SylowTI

/-- The lower-triangular unipotent subgroup $S \le \mathrm{SL}_2(p^r)$ consisting of matrices
$\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix}$. -/
def unipotentSubgroup (p r : ℕ) [Fact p.Prime] : Subgroup (SL2 p r) where
  carrier := {g : SL2 p r | g.1 0 0 = 1 ∧ g.1 0 1 = 0 ∧ g.1 1 1 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha.1, ha.2.1, hb.1, one_mul, zero_mul, add_zero]
    · rw [ha.1, ha.2.1, hb.2.1, hb.2.2, one_mul, zero_mul, add_zero]
    · rw [ha.2.2, hb.2.1, hb.2.2, mul_zero, mul_one, zero_add]
  inv_mem' {a} ha := by
    have hinv : (a⁻¹).1 = !![a.1 1 1, -a.1 0 1; -a.1 1 0, a.1 0 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
    change (a⁻¹).1 0 0 = 1 ∧ (a⁻¹).1 0 1 = 0 ∧ (a⁻¹).1 1 1 = 1
    rw [hinv]
    exact ⟨ha.2.2, by simp [ha.2.1], ha.1⟩

/-- The lower-triangular Borel subgroup $B \le \mathrm{SL}_2(p^r)$ consisting of matrices with
$(0, 1)$-entry equal to $0$. -/
def borelSL (p r : ℕ) [Fact p.Prime] : Subgroup (SL2 p r) where
  carrier := {g : SL2 p r | g.1 0 1 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    rw [ha, hb, mul_zero, zero_mul, add_zero]
  inv_mem' {a} ha := by
    have hinv : (a⁻¹).1 = !![a.1 1 1, -a.1 0 1; -a.1 1 0, a.1 0 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
    have ha0 : a.1 0 1 = 0 := ha
    change (a⁻¹).1 0 1 = 0
    rw [hinv]
    simp [ha0]

@[simp]
theorem mem_unipotentSubgroup_iff {p r : ℕ} [Fact p.Prime] (g : SL2 p r) :
    g ∈ unipotentSubgroup p r ↔ g.1 0 0 = 1 ∧ g.1 0 1 = 0 ∧ g.1 1 1 = 1 :=
  Iff.rfl

@[simp]
theorem mem_borelSL_iff {p r : ℕ} [Fact p.Prime] (g : SL2 p r) :
    g ∈ borelSL p r ↔ g.1 0 1 = 0 :=
  Iff.rfl

theorem unipotentSubgroup_le_borelSL (p r : ℕ) [Fact p.Prime] :
    unipotentSubgroup p r ≤ borelSL p r := fun _ hg ↦ hg.2.1

theorem sl2L_mem_unipotentSubgroup (p r : ℕ) [Fact p.Prime] (t : GaloisField p r) :
    sl2L p r t ∈ unipotentSubgroup p r := by
  simp [sl2L_coe]

theorem mem_unipotentSubgroup_iff_exists_sl2L {p r : ℕ} [Fact p.Prime] (g : SL2 p r) :
    g ∈ unipotentSubgroup p r ↔ ∃ t : GaloisField p r, sl2L p r t = g := by
  constructor
  · intro hg
    refine ⟨g.1 1 0, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2L_coe, hg.1, hg.2.1, hg.2.2]
  · rintro ⟨t, rfl⟩
    exact sl2L_mem_unipotentSubgroup p r t

private lemma sl2_inv_mul_sl2L_mul_entry01 (p r : ℕ) [Fact p.Prime] (g : SL2 p r)
    (t : GaloisField p r) :
    (g⁻¹ * sl2L p r t * g).1 0 1 = -t * (g.1 0 1) ^ 2 := by
  have hinv : (g⁻¹).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hinv, sl2L_coe]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma borel_mul_sl2L_mul_inv (p r : ℕ) [Fact p.Prime] {g : SL2 p r}
    (hg : g ∈ borelSL p r) (t : GaloisField p r) :
    g * sl2L p r t * g⁻¹ = sl2L p r ((g.1 1 1) ^ 2 * t) := by
  have hb : g.1 0 1 = 0 := hg
  have hdet : g.1 0 0 * g.1 1 1 = 1 := by
    have hd := g.2; rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hd; exact hd
  have hinv : (g⁻¹).1 = !![g.1 1 1, 0; -g.1 1 0, g.1 0 0] := by
    have h0 : (g⁻¹).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
    rw [h0, hb, neg_zero]
  have h00 : (g * sl2L p r t * g⁻¹).1 0 0 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hinv, sl2L_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hb, zero_mul, mul_zero, add_zero, mul_one]
    exact hdet
  have h01 : (g * sl2L p r t * g⁻¹).1 0 1 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hinv, sl2L_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hb, zero_mul, mul_zero, add_zero]
  have h10 : (g * sl2L p r t * g⁻¹).1 1 0 = (g.1 1 1) ^ 2 * t := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hinv, sl2L_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have h11 : (g * sl2L p r t * g⁻¹).1 1 1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hinv, sl2L_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add]
    rw [mul_comm, hdet]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · change (g * sl2L p r t * g⁻¹).1 0 0 = (sl2L p r ((g.1 1 1) ^ 2 * t)).1 0 0
    rw [h00, sl2L_coe]; rfl
  · change (g * sl2L p r t * g⁻¹).1 0 1 = (sl2L p r ((g.1 1 1) ^ 2 * t)).1 0 1
    rw [h01, sl2L_coe]; rfl
  · change (g * sl2L p r t * g⁻¹).1 1 0 = (sl2L p r ((g.1 1 1) ^ 2 * t)).1 1 0
    rw [h10, sl2L_coe]; rfl
  · change (g * sl2L p r t * g⁻¹).1 1 1 = (sl2L p r ((g.1 1 1) ^ 2 * t)).1 1 1
    rw [h11, sl2L_coe]; rfl

/-- The cardinality of the unipotent subgroup $S \le \mathrm{SL}_2(p^r)$ is $p^r$. -/
theorem unipotentSubgroup_card (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Nat.card (unipotentSubgroup p r) = p ^ r := by
  let e : GaloisField p r ≃ unipotentSubgroup p r :=
    { toFun := fun t ↦ ⟨sl2L p r t, sl2L_mem_unipotentSubgroup p r t⟩
      invFun := fun g ↦ g.1.1 1 0
      left_inv := fun t ↦ by simp [sl2L_coe]
      right_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl2L_coe, hg.1, hg.2.1, hg.2.2] }
  rw [← Nat.card_congr e, GaloisField.card p r (Nat.ne_zero_of_lt hr)]

/-- The index $[\mathrm{SL}_2(p^r) : S]$ equals $(p^r)^2 - 1$. -/
theorem sl2_quot_unipotentSubgroup_card (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Nat.card (SL2 p r ⧸ unipotentSubgroup p r) = (p ^ r) ^ 2 - 1 := by
  classical
  let G := SL2 p r; let F := GaloisField p r; let S := unipotentSubgroup p r
  have : Fintype F := Fintype.ofFinite F; have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ S) := Fintype.ofFinite (G ⧸ S)
  let col1 : G → {v : Fin 2 → F // v ≠ 0} := fun g ↦
    ⟨![g.1 0 1, g.1 1 1], fun h ↦ by
      have h0 : g.1 0 1 = 0 := congrFun h 0; have h1 : g.1 1 1 = 0 := congrFun h 1
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact g.2
      simp [h0, h1] at hdet⟩
  let qCol : G ⧸ S → {v : Fin 2 → F // v ≠ 0} := Quotient.lift col1 fun g₁ g₂ hrel ↦ by
    obtain ⟨t, ht⟩ := (mem_unipotentSubgroup_iff_exists_sl2L _).mp
      (QuotientGroup.leftRel_apply.mp hrel)
    have hmul : g₂ = g₁ * sl2L p r t := eq_mul_of_inv_mul_eq ht.symm
    ext i; rw [hmul]
    fin_cases i <;> simp [col1, Matrix.SpecialLinearGroup.coe_mul, sl2L_coe,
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
      have hmul_entry : ∀ a b : Fin 2, (g₁⁻¹ * g₂).1 a b =
          (g₁⁻¹).1 a 0 * g₂.1 0 b + (g₁⁻¹).1 a 1 * g₂.1 1 b := fun a b ↦ by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmul_entry, hg1inv]
        change g₁.1 1 1 * g₂.1 0 0 + (-g₁.1 0 1) * g₂.1 1 0 = 1
        rw [h01, h11]; linear_combination hd2
      · rw [hmul_entry, hg1inv]
        change g₁.1 1 1 * g₂.1 0 1 + (-g₁.1 0 1) * g₂.1 1 1 = 0
        rw [← h01, ← h11]; ring
      · rw [hmul_entry, hg1inv]
        change (-g₁.1 1 0) * g₂.1 0 1 + g₁.1 0 0 * g₂.1 1 1 = 1
        rw [← h01, ← h11]; linear_combination hd1
    · by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
        refine ⟨QuotientGroup.mk ⟨!![(v 1)⁻¹, 0; 0, v 1],
          by simp [Matrix.det_fin_two_of, inv_mul_cancel₀ hv1]⟩, ?_⟩
        ext i; change (col1 _).1 i = v i; fin_cases i <;> simp [col1, hv0]
      · refine ⟨QuotientGroup.mk ⟨!![0, v 0; -(v 0)⁻¹, v 1],
          by simp [Matrix.det_fin_two_of, mul_inv_cancel₀ hv0]⟩, ?_⟩
        ext i; change (col1 _).1 i = v i; fin_cases i <;> simp [col1]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective hbij, Fintype.card_subtype_compl,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card,
    GaloisField.card p r (Nat.ne_zero_of_lt hr), Fintype.card_unique]

/-- $|\mathrm{SL}_2(p^r)| = ((p^r)^2 - 1) p^r$. -/
theorem sl2_card (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Nat.card (SL2 p r) = ((p ^ r) ^ 2 - 1) * p ^ r := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (unipotentSubgroup p r),
    sl2_quot_unipotentSubgroup_card p r hr, unipotentSubgroup_card p r hr]

/-- The lower-triangular unipotent subgroup as a Sylow $p$-subgroup of $\mathrm{SL}_2(p^r)$. -/
noncomputable def unipotentSylow (p r : ℕ) [hp : Fact p.Prime] (hr : 1 ≤ r) :
    Sylow p (SL2 p r) :=
  Sylow.ofCard (unipotentSubgroup p r) <| by
    rw [unipotentSubgroup_card p r hr, sl2_card p r hr]
    have hpr_ge : 2 ≤ p ^ r := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
    have hq_ne : (p ^ r) ^ 2 - 1 ≠ 0 := by
      have : 4 ≤ (p ^ r) ^ 2 := by nlinarith
      omega
    have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
    have hndvd : ¬ p ∣ (p ^ r) ^ 2 - 1 := by
      intro hd
      have hsq : p ∣ (p ^ r) ^ 2 := dvd_pow (dvd_pow_self p (Nat.ne_zero_of_lt hr)) (by decide)
      have h1 : 1 ≤ (p ^ r) ^ 2 := Nat.one_le_pow _ _ (pow_pos hp.out.pos r)
      rw [← Nat.sub_add_cancel h1] at hsq
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hd).mp hsq)
    rw [Nat.factorization_mul hq_ne hpr_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, hp.out.factorization_self, mul_one]

@[simp]
theorem unipotentSylow_coe (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    (unipotentSylow p r hr : Subgroup (SL2 p r)) = unipotentSubgroup p r := by
  simp [unipotentSylow]

/-- The normalizer of `unipotentSubgroup p r` in $\mathrm{SL}_2(p^r)$ is the Borel subgroup
`borelSL p r` (`LiftingRepresentations.tex`, line 337). -/
theorem normalizer_unipotentSubgroup (p r : ℕ) [Fact p.Prime] :
    Subgroup.normalizer (unipotentSubgroup p r : Set (SL2 p r)) = borelSL p r := by
  ext g
  rw [Subgroup.mem_normalizer_iff, mem_borelSL_iff]
  constructor
  · intro hg
    have hm : g * (g⁻¹ * sl2L p r 1 * g) * g⁻¹ ∈ unipotentSubgroup p r := by
      rw [show g * (g⁻¹ * sl2L p r 1 * g) * g⁻¹ = sl2L p r 1 by group]
      exact sl2L_mem_unipotentSubgroup p r 1
    have hmem : g⁻¹ * sl2L p r 1 * g ∈ unipotentSubgroup p r :=
      (hg (g⁻¹ * sl2L p r 1 * g)).mpr hm
    have h01 := hmem.2.1
    change (g⁻¹ * sl2L p r 1 * g).1 0 1 = 0 at h01
    rw [sl2_inv_mul_sl2L_mul_entry01, neg_one_mul, neg_eq_zero] at h01
    exact sq_eq_zero_iff.mp h01
  · intro hg h
    constructor
    · intro hh
      obtain ⟨t, rfl⟩ := (mem_unipotentSubgroup_iff_exists_sl2L h).mp hh
      rw [borel_mul_sl2L_mul_inv p r hg t]
      exact sl2L_mem_unipotentSubgroup p r _
    · intro hh
      obtain ⟨t, ht⟩ := (mem_unipotentSubgroup_iff_exists_sl2L _).mp hh
      have hg_inv : g⁻¹ ∈ borelSL p r := (borelSL p r).inv_mem hg
      have heq : h = g⁻¹ * (g * h * g⁻¹) * g := by group
      rw [heq, ← ht, show g⁻¹ * sl2L p r t * g = g⁻¹ * sl2L p r t * (g⁻¹)⁻¹ by rw [inv_inv],
        borel_mul_sl2L_mul_inv p r hg_inv t]
      exact sl2L_mem_unipotentSubgroup p r _

/-- `unipotentSylow p r` is a trivial intersection (TI) Sylow $p$-subgroup of
$\mathrm{SL}_2(p^r)$: any distinct Sylow $p$-subgroup intersects it trivially. -/
theorem unipotentSylow_ti (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (T : Sylow p (SL2 p r))
    (hT : (T : Subgroup (SL2 p r)) ≠ unipotentSylow p r hr) :
    (unipotentSylow p r hr : Subgroup (SL2 p r)) ⊓ (T : Subgroup (SL2 p r)) = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxS, hxT⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL2 p r) (unipotentSylow p r hr) T
  have hg_not_N : g ∉ borelSL p r := by
    intro hgB
    have hgN : g ∈ Subgroup.normalizer (unipotentSylow p r hr : Set (SL2 p r)) := by
      change g ∈ Subgroup.normalizer ((unipotentSylow p r hr : Subgroup (SL2 p r)) : Set (SL2 p r))
      rw [unipotentSylow_coe, normalizer_unipotentSubgroup]
      exact hgB
    have hsm : g • unipotentSylow p r hr = unipotentSylow p r hr :=
      (Sylow.smul_eq_iff_mem_normalizer).mpr hgN
    rw [hsm] at hg
    exact hT (congrArg (fun P : Sylow p (SL2 p r) ↦ (P : Subgroup (SL2 p r))) hg.symm)
  rw [mem_borelSL_iff] at hg_not_N
  rw [unipotentSylow_coe] at hxS
  obtain ⟨t, rfl⟩ := (mem_unipotentSubgroup_iff_exists_sl2L x).mp hxS
  have hx_conj : g⁻¹ * sl2L p r t * g ∈ unipotentSubgroup p r := by
    have hx' :
        sl2L p r t ∈ ((g • unipotentSylow p r hr : Sylow p (SL2 p r)) : Subgroup (SL2 p r)) :=
      hg ▸ hxT
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx'
    have hx'' : g⁻¹ * sl2L p r t * g ∈ (unipotentSylow p r hr : Subgroup (SL2 p r)) := by
      simpa [MulAut.smul_def, MulAut.conj_inv_apply, mul_assoc] using hx'
    rwa [unipotentSylow_coe] at hx''
  have h01 := hx_conj.2.1
  rw [sl2_inv_mul_sl2L_mul_entry01] at h01
  rcases mul_eq_zero.mp h01 with ht0 | hg0
  · rw [neg_eq_zero.mp ht0, sl2L_zero]; exact Subgroup.one_mem _
  · exact absurd (sq_eq_zero_iff.mp hg0) hg_not_N

end SL2SylowTI

section TeichmullerAndProduct

/-- Multiplicative Teichmüller unit lift `(ZMod p)ˣ →* ℤ_[p]ˣ` built from
`ZMod.teichmullerChar p`. -/
noncomputable def zmodTeichmuller (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℤ_[p]ˣ where
  toFun u :=
    { val := ZMod.teichmullerChar p u.1
      inv := ZMod.teichmullerChar p (u⁻¹).1
      val_inv := by
        have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [← map_mul, hu, map_one]
      inv_val := by
        have hu : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [← map_mul, hu, map_one] }
  map_one' := Units.ext (by dsimp; rw [map_one])
  map_mul' u v := Units.ext (by dsimp; rw [map_mul])

@[simp]
theorem zmodTeichmuller_coe (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    ((zmodTeichmuller p u : ℤ_[p]ˣ) : ℤ_[p]) = ZMod.teichmullerChar p u.1 :=
  (rfl)

theorem padicInt_toZMod_zmodTeichmuller (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    PadicInt.toZMod ((zmodTeichmuller p u : ℤ_[p]ˣ) : ℤ_[p]) = (u : ZMod p) :=
  ZMod.toZMod_teichmullerChar u.1

/-- Direct product of two `ℤ_[p]`-liftable $\mathbb{F}_p G$-modules is `ℤ_[p]`-liftable. -/
theorem liftsToPadicInt_repProd {p : ℕ} [Fact p.Prime] {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
    (h₁ : LiftsToPadicInt p ρ₁) (h₂ : LiftsToPadicInt p ρ₂) :
    LiftsToPadicInt p (ρ₁.prod ρ₂) := by
  rw [liftsToPadicInt_def] at h₁ h₂ ⊢
  obtain ⟨W₁, _, _, hFr1, hFn1, ρW₁, hI1⟩ := h₁
  obtain ⟨W₂, _, _, hFr2, hFn2, ρW₂, hI2⟩ := h₂
  rw [isoRep_iff] at hI1 hI2
  obtain ⟨e₁, he₁⟩ := hI1
  obtain ⟨e₂, he₂⟩ := hI2
  let f : QuotientModP p ℤ_[p] (W₁ × W₂) →ₗ[ZMod p]
      QuotientModP p ℤ_[p] W₁ × QuotientModP p ℤ_[p] W₂ :=
    QuotientModP.liftAddHom p
      { toFun := fun xy ↦ (QuotientModP.mk p xy.1, QuotientModP.mk p xy.2)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
  let g1 : QuotientModP p ℤ_[p] W₁ →ₗ[ZMod p] QuotientModP p ℤ_[p] (W₁ × W₂) :=
    QuotientModP.liftAddHom p
      { toFun := fun x ↦ QuotientModP.mk p (x, (0 : W₂))
        map_zero' := QuotientModP.mk_zero p
        map_add' := fun _ _ ↦ by rw [← QuotientModP.mk_add, Prod.mk_add_mk, add_zero] }
  let g2 : QuotientModP p ℤ_[p] W₂ →ₗ[ZMod p] QuotientModP p ℤ_[p] (W₁ × W₂) :=
    QuotientModP.liftAddHom p
      { toFun := fun y ↦ QuotientModP.mk p ((0 : W₁), y)
        map_zero' := QuotientModP.mk_zero p
        map_add' := fun _ _ ↦ by rw [← QuotientModP.mk_add, Prod.mk_add_mk, zero_add] }
  let eProd : QuotientModP p ℤ_[p] (W₁ × W₂) ≃ₗ[ZMod p]
      (QuotientModP p ℤ_[p] W₁ × QuotientModP p ℤ_[p] W₂) :=
    LinearEquiv.ofLinearMap f (g1.coprod g2)
      (LinearMap.ext fun ⟨a, b⟩ ↦ by
        rcases QuotientModP.mk_surjective p a with ⟨w₁, rfl⟩
        rcases QuotientModP.mk_surjective p b with ⟨w₂, rfl⟩
        simp [f, g1, g2, ← QuotientModP.mk_add])
      (LinearMap.ext fun q ↦ by
        rcases QuotientModP.mk_surjective p q with ⟨⟨w₁, w₂⟩, rfl⟩
        simp [f, g1, g2, ← QuotientModP.mk_add])
  refine ⟨W₁ × W₂, inferInstance, inferInstance, inferInstance, inferInstance,
    ρW₁.prod ρW₂, (isoRep_iff _ _).mpr ⟨eProd.trans (e₁.prodCongr e₂), fun g q ↦ ?_⟩⟩
  rcases QuotientModP.mk_surjective p q with ⟨⟨w₁, w₂⟩, rfl⟩
  rw [quotientPrimeRep_apply_mk]
  have hf : eProd (QuotientModP.mk p (R := ℤ_[p]) (w₁, w₂)) =
      (QuotientModP.mk p w₁, QuotientModP.mk p w₂) := by
    dsimp only [eProd, LinearEquiv.coe_ofLinearMap, f]
    rw [QuotientModP.liftAddHom_mk]
    rfl
  have hf' : eProd (QuotientModP.mk p (R := ℤ_[p]) ((ρW₁.prod ρW₂) g (w₁, w₂))) =
      (QuotientModP.mk p (ρW₁ g w₁), QuotientModP.mk p (ρW₂ g w₂)) := by
    dsimp only [eProd, LinearEquiv.coe_ofLinearMap, f]
    rw [QuotientModP.liftAddHom_mk]
    rfl
  simp only [LinearEquiv.trans_apply]
  rw [hf, hf']
  ext
  · change e₁ (QuotientModP.mk p (ρW₁ g w₁)) = ρ₁ g (e₁ (QuotientModP.mk p w₁))
    rw [← quotientPrimeRep_apply_mk, he₁ g]
  · change e₂ (QuotientModP.mk p (ρW₂ g w₂)) = ρ₂ g (e₂ (QuotientModP.mk p w₂))
    rw [← quotientPrimeRep_apply_mk, he₂ g]

end TeichmullerAndProduct

end Papers.arxiv_2411_16379
