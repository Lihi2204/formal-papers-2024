module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Polynomials whose divisors
   are enumerated by $SL_2(N_0)$", arXiv:2405.03552 (v1), https://arxiv.org/abs/2405.03552v1.
   Original paper copyright (c) 2024 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03552.Defs

/-!
# Equivariant Maps, Enumerable Polynomials, and the Canonical Map $\hat{F}_f$

This module formalizes the second part of Section 2 of Anton Shakov, *Polynomials in
$\mathbf{Z}[x]$ whose divisors are enumerated by $SL_2(\mathbf{N}_0)$* (`arXiv:2405.03552v1`),
establishing the equivariance of $\Phi_\beta$ ($\beta \ge 0$) and $\Psi_\beta$ ($\beta \ge 1$),
nonvanishing and root-normalization properties of enumerable polynomials, uniqueness of bijective
equivariant maps, the canonical orbit map $\hat{F}_f$, and sign invariance $\hat{F}_{-f} =
\hat{F}_f$.

## Main declarations

* **Equivariance (Section 2)**:
  `IsEquivariantMap`, `isEquivariantMap_of_genS_and_comp`, `PhiMap_genS_mul`, `PhiMap_comp`,
  `isEquivariantMap_phiMap`, `PsiMap_genS_mul`, `PsiMap_comp_of_pos`,
  `isEquivariantMap_psiMap_of_pos`, `psiMap_zero_genT_mul_genT_discrepancy`,
  `not_isEquivariantMap_psiMap_zero`.
* **Enumerable polynomials, uniqueness, $\hat{F}_f$, and sign invariance (Section 2)**:
  `IsEnumerable`, `IsEnumerable.zero_pair_notMem_divisorPairs`, `IsEnumerable.eval_ne_zero`,
  `apply_one_eq_one_zero_of_bijective`, `IsEnumerable.natAbs_eval_zero`,
  `bijective_equivariantMap_unique`, `FHat`, `FHatDiv`, `isEquivariantMap_FHatDiv`, `FHat_comp`,
  `FHat_genS_pow`, `FHat_genT_pow`, `FHat_first_three_rows`, `FHat_symbolic_tree_discrepancy`,
  `isEnumerable_iff_bijective_FHatDiv`, `FHat_neg`, `isEnumerable_neg_iff`.

## Source correspondence

* Section 2: `\label{prop_equivariant}`
  (`isEquivariantMap_of_genS_and_comp`), Proposition 2.15 equivariance of $\Phi_\beta$ and
  $\Psi_\beta$ (`isEquivariantMap_phiMap`, `isEquivariantMap_psiMap_of_pos`), `IsEnumerable`,
  `\label{lemma_(0,n)}` (`IsEnumerable.zero_pair_notMem_divisorPairs`),
  `\label{cor_nonvanishing}` (`IsEnumerable.eval_ne_zero`), `\label{lemma_F(I)=(1,0)}`
  (`apply_one_eq_one_zero_of_bijective`), `\label{uniqueness of st pres map}`
  (`bijective_equivariantMap_unique`), `FHat` / `FHatDiv` and its 3-row TikZ trees
  (`FHat_first_three_rows`), and `\label{f -f lemma}` (`FHat_neg`, `isEnumerable_neg_iff`).

## Formalization Notes

* Section 2 (`arXiv:2405.03552v1`, Proposition 2.15, line 575): every $\Phi_\beta$ ($\beta \ge 0$)
  and every $\Psi_\beta$ with $\beta \ge 1$ is equivariant (`isEquivariantMap_phiMap`,
  `isEquivariantMap_psiMap_of_pos`), whereas at $\beta = 0$ the root $\psi_0(1) = 0$ prevents
  $\Psi_0$ from being equivariant (`not_isEquivariantMap_psiMap_zero`).
* Section 2 (`arXiv:2405.03552v1`, lines 704, 710, 724--746): in the symbolic 3-row $\hat{F}_f$
  tree, lines 704 and 710 write $\bar{S}\bar{T}_f(1, 0)$ and $\bar{T}_f\bar{S}(1, 0)$ in
  left-to-right path order rather than right-to-left composition order
  $\bar{T}_f(\bar{S}(1, 0))$ and $\bar{S}(\bar{T}_f(1, 0))$, and the evaluated tree on lines
  724--746 additionally uses $|f(0)| = 1$ (`FHat_first_three_rows`,
  `FHat_symbolic_tree_discrepancy`).
-/

public section

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial

section Equivariance

/-- A map `F : SpecialLinearNat → divisorPairs f` is *equivariant* if it intertwines left
multiplication by `genS` and `genT` with `sBar` and `tBar f`. -/
def IsEquivariantMap (f : ℤ[X]) (F : SpecialLinearNat → divisorPairs f) : Prop :=
  ∀ A : SpecialLinearNat,
    (F (genS * A) : ℕ × ℕ) = sBar (F A : ℕ × ℕ) ∧
      (F (genT * A) : ℕ × ℕ) = tBar f (F A : ℕ × ℕ)

/-- Definitional equality for `IsEquivariantMap`. -/
theorem isEquivariantMap_def (f : ℤ[X]) (F : SpecialLinearNat → divisorPairs f) :
    IsEquivariantMap f F =
      ∀ A : SpecialLinearNat,
        (F (genS * A) : ℕ × ℕ) = sBar (F A : ℕ × ℕ) ∧
          (F (genT * A) : ℕ × ℕ) = tBar f (F A : ℕ × ℕ) := by rfl

/-- Unfolding characterization of `IsEquivariantMap`. -/
@[simp, grind =]
theorem isEquivariantMap_iff {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f} :
    IsEquivariantMap f F ↔
      ∀ A : SpecialLinearNat,
        (F (genS * A) : ℕ × ℕ) = sBar (F A : ℕ × ℕ) ∧
          (F (genT * A) : ℕ × ℕ) = tBar f (F A : ℕ × ℕ) := by rfl

/-- `genS`-equivariance projection of `IsEquivariantMap`. -/
theorem IsEquivariantMap.map_genS_mul {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hF : IsEquivariantMap f F) (A : SpecialLinearNat) :
    (F (genS * A) : ℕ × ℕ) = sBar (F A : ℕ × ℕ) := (hF A).1

/-- `genT`-equivariance projection of `IsEquivariantMap`. -/
theorem IsEquivariantMap.map_genT_mul {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hF : IsEquivariantMap f F) (A : SpecialLinearNat) :
    (F (genT * A) : ℕ × ℕ) = tBar f (F A : ℕ × ℕ) := (hF A).2

/-- Every equivariant map `F` agrees with the orbit map `A ↦ sl2Action f A (F 1).1`. -/
theorem IsEquivariantMap.eq_sl2Action {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hF : IsEquivariantMap f F) (A : SpecialLinearNat) :
    (F A : ℕ × ℕ) = sl2Action f A (F 1 : ℕ × ℕ) := by
  suffices ∀ w : FreeMonoid Bool,
      (F (freeMonoidEquiv w) : ℕ × ℕ) = sl2Action f (freeMonoidEquiv w) (F 1 : ℕ × ℕ) by
    simpa using this (freeMonoidEquiv.symm A)
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b w ih =>
    cases b
    · rw [map_mul, freeMonoidEquiv_of_false, hF.map_genS_mul, sl2Action_genS_mul, ih]
    · rw [map_mul, freeMonoidEquiv_of_true, hF.map_genT_mul, sl2Action_genT_mul, ih]

/-- Sufficient criterion for equivariance: if `F` intertwines `genS`
with `sBar` and `SpecialLinearNat.comp` with `cBar f`, then `F` is equivariant. -/
theorem isEquivariantMap_of_genS_and_comp {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hS : ∀ A : SpecialLinearNat, (F (genS * A) : ℕ × ℕ) = sBar (F A : ℕ × ℕ))
    (hC : ∀ A : SpecialLinearNat,
      (F (SpecialLinearNat.comp A) : ℕ × ℕ) = cBar f (F A : ℕ × ℕ)) :
    IsEquivariantMap f F := fun A ↦
  ⟨hS A, by rw [genT_mul_eq_comp_genS_comp, hC, hS, hC, tBar_def]⟩

/-- `PhiMap β` intertwines left multiplication by `genS` with `sBar` for all `β : ℕ`. -/
theorem PhiMap_genS_mul (β : ℕ) (A : SpecialLinearNat) :
    (PhiMap β (genS * A) : ℕ × ℕ) = sBar (PhiMap β A : ℕ × ℕ) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `PhiMap β` intertwines `SpecialLinearNat.comp` with `cBar (phiPoly β)` for all `β : ℕ`. -/
theorem PhiMap_comp (β : ℕ) (A : SpecialLinearNat) :
    (PhiMap β (SpecialLinearNat.comp A) : ℕ × ℕ) = cBar (phiPoly β) (PhiMap β A : ℕ × ℕ) := by
  set a := toNatMatrix A 0 0
  set b := toNatMatrix A 0 1
  set c := toNatMatrix A 1 0
  set d := toNatMatrix A 1 1
  set m := a ^ 2 + β * a * b + b ^ 2
  set m' := d ^ 2 + β * d * c + c ^ 2
  set n := a * c + β * b * c + b * d
  have hpos : 0 < m := by simpa [PhiMap_coe, a, b, m] using PhiMap_fst_pos β A
  have hprod : m * m' = n ^ 2 + β * n + 1 := by
    have hdet : (a : ℤ) * d - (b : ℤ) * c = 1 := by have h := det_nat_eq A; zify at h; linarith
    dsimp only [m, m', n]
    zify
    calc ((a : ℤ) ^ 2 + (β : ℤ) * a * b + b ^ 2) * (d ^ 2 + (β : ℤ) * d * c + c ^ 2)
        = ((a : ℤ) ^ 2 + (β : ℤ) * a * b + b ^ 2) * (c ^ 2 + (β : ℤ) * c * d + d ^ 2) := by ring
      _ = _ := by
        rw [diophantus_add_identity (β : ℤ) a b c d, hdet]
        ring
  have heval : ((phiPoly (β : ℤ)).eval (n : ℤ)).natAbs = n ^ 2 + β * n + 1 := by
    have hev : (phiPoly (β : ℤ)).eval (n : ℤ) = ((n ^ 2 + β * n + 1 : ℕ) : ℤ) := by
      rw [eval_phiPoly]; push_cast; ring
    rw [hev, Int.natAbs_natCast]
  ext
  · rw [cBar_fst, PhiMap_coe, PhiMap_coe]
    simp only [toNatMatrix_comp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    change m' = ((phiPoly (β : ℤ)).eval (n : ℤ)).natAbs / m
    rw [heval, ← hprod]
    exact (Nat.mul_div_right m' hpos).symm
  · simp [PhiMap_coe]; ring

/-- Every map `PhiMap β` (`β : ℕ`) is equivariant. -/
theorem isEquivariantMap_phiMap (β : ℕ) : IsEquivariantMap (phiPoly β) (PhiMap β) :=
  isEquivariantMap_of_genS_and_comp (PhiMap_genS_mul β) (PhiMap_comp β)

/-- `PsiMap β` intertwines left multiplication by `genS` with `sBar` for all `β : ℕ`. -/
theorem PsiMap_genS_mul (β : ℕ) (A : SpecialLinearNat) :
    (PsiMap β (genS * A) : ℕ × ℕ) = sBar (PsiMap β A : ℕ × ℕ) := by
  have h00 : toNatMatrix (genS * A) 0 0 = toNatMatrix A 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : toNatMatrix (genS * A) 0 1 = toNatMatrix A 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : toNatMatrix (genS * A) 1 0 = toNatMatrix A 0 0 + toNatMatrix A 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : toNatMatrix (genS * A) 1 1 = toNatMatrix A 0 1 + toNatMatrix A 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hab : toNatMatrix A 0 1 < toNatMatrix A 0 0
  · have hab' : toNatMatrix (genS * A) 0 1 < toNatMatrix (genS * A) 0 0 := by omega
    rw [PsiMap_coe, PsiMap_coe, psiMapPair_eq_of_lt β hab', psiMapPair_eq_of_lt β hab,
      h00, h01, h10, h11, sBar_mk]
    ext
    · rfl
    · dsimp only
      have hsq := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
      have hmul := mul_le_mul_of_lt_first_row hab
      have hmul' : toNatMatrix A 0 1 * (toNatMatrix A 0 1 + toNatMatrix A 1 1) ≤
          toNatMatrix A 0 0 * (toNatMatrix A 0 0 + toNatMatrix A 1 0) := by nlinarith
      zify [le_trans hsq (Nat.le_add_right _ _), le_trans hmul (Nat.le_add_right _ _),
        le_trans hmul' (Nat.le_add_right _ _)]
      ring
  · have hle : toNatMatrix A 0 0 ≤ toNatMatrix A 0 1 := by omega
    have hle' : toNatMatrix (genS * A) 0 0 ≤ toNatMatrix (genS * A) 0 1 := by omega
    rw [PsiMap_coe, PsiMap_coe, psiMapPair_eq_of_le β hle', psiMapPair_eq_of_le β hle,
      h00, h01, h10, h11, sBar_mk]
    ext
    · rfl
    · dsimp only
      have hsq := Nat.pow_le_pow_left hle 2
      have hmul := Nat.le_of_lt (snd_row_lt_and_mul_lt_of_le_first_row hle).2
      have hmul' : toNatMatrix A 0 0 * (toNatMatrix A 0 0 + toNatMatrix A 1 0) ≤
          toNatMatrix A 0 1 * (toNatMatrix A 0 1 + toNatMatrix A 1 1) := by nlinarith
      zify [le_trans hsq (Nat.le_add_right _ _), le_trans hmul (Nat.le_add_right _ _),
        le_trans hmul' (Nat.le_add_right _ _)]
      ring

/-- For `1 ≤ β`, `PsiMap β` intertwines `SpecialLinearNat.comp` with `cBar (psiPoly β)`. -/
theorem PsiMap_comp_of_pos {β : ℕ} (hβ : 1 ≤ β) (A : SpecialLinearNat) :
    (PsiMap β (SpecialLinearNat.comp A) : ℕ × ℕ) =
      cBar (psiPoly β) (PsiMap β A : ℕ × ℕ) := by
  by_cases hA1 : A = 1
  · subst hA1; ext <;> simp
  · have hpos : 0 < (PsiMap β A : ℕ × ℕ).1 := PsiMap_fst_pos_of_pos hβ A
    set a := toNatMatrix A 0 0
    set b := toNatMatrix A 0 1
    set c := toNatMatrix A 1 0
    set d := toNatMatrix A 1 1
    have hdet : (a : ℤ) * d - (b : ℤ) * c = 1 := by have h := det_nat_eq A; zify at h; linarith
    ext
    · rw [cBar_fst]
      suffices hprod : ((PsiMap β A : ℕ × ℕ).1 : ℤ) *
          ((PsiMap β (SpecialLinearNat.comp A) : ℕ × ℕ).1 : ℤ) =
          (psiPoly (β : ℤ)).eval ((PsiMap β A : ℕ × ℕ).2 : ℤ) by
        have hn_pos : 1 ≤ (PsiMap β A : ℕ × ℕ).2 := by
          by_contra hn0
          have hz : (PsiMap β A : ℕ × ℕ).2 = 0 := by omega
          rw [hz, eval_psiPoly] at hprod
          simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, add_zero, zero_sub] at hprod
          have hnn := mul_nonneg (Nat.cast_nonneg (α := ℤ) (PsiMap β A : ℕ × ℕ).1)
            (Nat.cast_nonneg (α := ℤ) (PsiMap β (SpecialLinearNat.comp A) : ℕ × ℕ).1)
          linarith
        have hev_pos := psiPoly_eval_pos_of_pos (show (0 : ℤ) < β by exact_mod_cast hβ) hn_pos
        have hnat : (PsiMap β A : ℕ × ℕ).1 * (PsiMap β (SpecialLinearNat.comp A) : ℕ × ℕ).1 =
            ((psiPoly (β : ℤ)).eval ((PsiMap β A : ℕ × ℕ).2 : ℤ)).natAbs := by
          zify; rw [abs_of_pos hev_pos]; exact hprod
        rw [← hnat]; exact (Nat.mul_div_right _ hpos).symm
      rw [eval_psiPoly, PsiMap_coe, PsiMap_coe, psiMapPair_def, psiMapPair_def]
      simp only [toNatMatrix_comp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      change ((max a b ^ 2 + β * a * b - min a b ^ 2 : ℕ) : ℤ) *
          ((max d c ^ 2 + β * d * c - min d c ^ 2 : ℕ) : ℤ) =
        ((max (a * c) (b * d) + β * b * c - min (a * c) (b * d) : ℕ) : ℤ) ^ 2 +
          (β : ℤ) * ((max (a * c) (b * d) + β * b * c - min (a * c) (b * d) : ℕ) : ℤ) - 1
      by_cases hab : b < a
      · have hle := Nat.le_of_lt hab
        have hmul := mul_le_mul_of_lt_first_row hab
        have hdc := snd_row_ge_of_lt_first_row hab hA1
        rw [max_eq_left hle, min_eq_right hle, max_eq_right hdc, min_eq_left hdc,
          max_eq_left hmul, min_eq_right hmul]
        zify [le_trans (Nat.pow_le_pow_left hle 2) (Nat.le_add_right _ _),
          le_trans (Nat.pow_le_pow_left hdc 2) (Nat.le_add_right _ _),
          le_trans hmul (Nat.le_add_right _ _)]
        have hid := diophantus_sub_identity (β : ℤ) a b c d; rw [hdet] at hid; linarith
      · have hle : a ≤ b := by omega
        obtain ⟨hcd, hmul⟩ := snd_row_lt_and_mul_lt_of_le_first_row hle
        have hcd_le := Nat.le_of_lt hcd
        have hmul_le := Nat.le_of_lt hmul
        rw [max_eq_right hle, min_eq_left hle, max_eq_left hcd_le, min_eq_right hcd_le,
          max_eq_right hmul_le, min_eq_left hmul_le]
        zify [le_trans (Nat.pow_le_pow_left hle 2) (Nat.le_add_right _ _),
          le_trans (Nat.pow_le_pow_left hcd_le 2) (Nat.le_add_right _ _),
          le_trans hmul_le (Nat.le_add_right _ _)]
        have hid := diophantus_sub_swap_identity (β : ℤ) a b c d; rw [hdet] at hid; linarith
    · rw [cBar_snd, PsiMap_coe, PsiMap_coe, psiMapPair_def, psiMapPair_def]
      simp only [toNatMatrix_comp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      change max (d * b) (c * a) + β * c * b - min (d * b) (c * a) =
        max (a * c) (b * d) + β * b * c - min (a * c) (b * d)
      rw [mul_comm d b, mul_comm c a, max_comm (b * d) (a * c), min_comm (b * d) (a * c),
        mul_right_comm β c b]

/-- Every map `PsiMap β` with `1 ≤ β` is equivariant. -/
theorem isEquivariantMap_psiMap_of_pos {β : ℕ} (hβ : 1 ≤ β) :
    IsEquivariantMap (psiPoly β) (PsiMap β) :=
  isEquivariantMap_of_genS_and_comp (PsiMap_genS_mul β) (PsiMap_comp_of_pos hβ)

/-- Explicit counterexample evaluation at `β = 0`: `(PsiMap 0 (genT * genT)).1 = (3, 2)` while
`tBar (psiPoly 0) (PsiMap 0 genT).1 = (0, 1)`. -/
theorem psiMap_zero_genT_mul_genT_discrepancy :
    (PsiMap 0 genT : ℕ × ℕ) = (0, 1) ∧
      (PsiMap 0 (genT * genT) : ℕ × ℕ) = (3, 2) ∧
      tBar (psiPoly 0) (PsiMap 0 genT : ℕ × ℕ) = (0, 1) :=
  ⟨by ext <;> simp,
   by ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
   by ext <;> simp⟩

/-- `PsiMap 0` is not equivariant. -/
theorem not_isEquivariantMap_psiMap_zero : ¬ IsEquivariantMap (psiPoly 0) (PsiMap 0) := by
  intro heq
  obtain ⟨_, h1, h2⟩ := psiMap_zero_genT_mul_genT_discrepancy
  have hT := heq.map_genT_mul genT
  rw [h1, h2] at hT
  simpa using congrArg Prod.fst hT

end Equivariance

section EnumerableAndFHat

/-- An integer polynomial `f : ℤ[X]` is *enumerable* (by $SL_2(\mathbb{N}_0)$) if there exists a
bijective equivariant map `F : SpecialLinearNat → divisorPairs f`. -/
def IsEnumerable (f : ℤ[X]) : Prop :=
  ∃ F : SpecialLinearNat → divisorPairs f, Function.Bijective F ∧ IsEquivariantMap f F

/-- Definitional equality for `IsEnumerable`. -/
theorem isEnumerable_def (f : ℤ[X]) :
    IsEnumerable f =
      ∃ F : SpecialLinearNat → divisorPairs f, Function.Bijective F ∧ IsEquivariantMap f F := by
  rfl

/-- Unfolding characterization of `IsEnumerable`. -/
theorem isEnumerable_iff {f : ℤ[X]} :
    IsEnumerable f ↔
      ∃ F : SpecialLinearNat → divisorPairs f, Function.Bijective F ∧ IsEquivariantMap f F := by
  rfl

/-- If `F : SpecialLinearNat → divisorPairs f` is bijective and equivariant, then `(0, n)` never
belongs to `divisorPairs f`. -/
theorem zero_pair_notMem_divisorPairs_of_bijective {f : ℤ[X]}
    {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F) (n : ℕ) :
    (0, n) ∉ divisorPairs f := by
  intro hn
  obtain ⟨A, hA⟩ := hbij.2 ⟨(0, n), hn⟩
  have hSA : F (genS * A) = F A := by
    apply Subtype.ext; rw [heq.map_genS_mul, hA]; simp
  have heqA : genS * A = 1 * A := by rw [one_mul]; exact hbij.1 hSA
  exact genS_ne_one (mul_right_cancel heqA)

/-- For every enumerable polynomial `f`, `(0, n) ∉ divisorPairs f` for all `n : ℕ`. -/
theorem IsEnumerable.zero_pair_notMem_divisorPairs {f : ℤ[X]} (hf : IsEnumerable f) (n : ℕ) :
    (0, n) ∉ divisorPairs f :=
  let ⟨_, hbij, heq⟩ := hf; zero_pair_notMem_divisorPairs_of_bijective hbij heq n

/-- If `F : SpecialLinearNat → divisorPairs f` is bijective and equivariant, then `f` is
nonvanishing on `ℕ`. -/
theorem eval_ne_zero_of_bijective {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F) (n : ℕ) :
    f.eval (n : ℤ) ≠ 0 :=
  fun h0 ↦ zero_pair_notMem_divisorPairs_of_bijective hbij heq n (by simp [h0])

/-- Every enumerable polynomial `f` is nonvanishing on `ℕ`. -/
theorem IsEnumerable.eval_ne_zero {f : ℤ[X]} (hf : IsEnumerable f) (n : ℕ) :
    f.eval (n : ℤ) ≠ 0 :=
  let ⟨_, hbij, heq⟩ := hf; eval_ne_zero_of_bijective hbij heq n

private lemma snd_pos_of_ne_one_of_bijective {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F)
    {A : SpecialLinearNat} (hA : A ≠ 1) : 0 < (F A : ℕ × ℕ).2 := by
  have hf_ne := eval_ne_zero_of_bijective hbij heq
  rcases left_factor_uniqueness hA with ⟨⟨B, rfl⟩, _⟩ | ⟨⟨B, rfl⟩, _⟩
  · rw [heq.map_genS_mul, sBar_snd]
    have := Nat.pos_of_ne_zero (fst_ne_zero_of_mem_divisorPairs (F B).2 (hf_ne _)); omega
  · rw [heq.map_genT_mul, tBar_snd]
    have hpos := Nat.pos_of_ne_zero (cBar_fst_ne_zero (F B).2 (hf_ne _))
    rw [cBar_fst] at hpos; omega

/-- Every bijective equivariant map `F : SpecialLinearNat → divisorPairs f` sends `1` to
`(1, 0)`. -/
theorem apply_one_eq_one_zero_of_bijective {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F) :
    F 1 = ⟨(1, 0), one_zero_mem_divisorPairs f⟩ := by
  obtain ⟨A, hA⟩ := hbij.2 ⟨(1, 0), one_zero_mem_divisorPairs f⟩
  have hA1 : A = 1 := by
    by_contra hne
    have hpos := snd_pos_of_ne_one_of_bijective hbij heq hne
    rw [hA] at hpos; simp at hpos
  rwa [← hA1]

/-- If `F : SpecialLinearNat → divisorPairs f` is bijective and equivariant, then `|f(0)| = 1`. -/
theorem natAbs_eval_zero_eq_one_of_bijective {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F) :
    (f.eval 0).natAbs = 1 := by
  obtain ⟨A, hA⟩ :=
    hbij.2 ⟨((f.eval 0).natAbs, 0), natAbs_eval_mem_divisorPairs f 0⟩
  have hA1 : A = 1 := by
    by_contra hne
    have hpos := snd_pos_of_ne_one_of_bijective hbij heq hne
    rw [hA] at hpos; simp at hpos
  subst hA1
  rw [apply_one_eq_one_zero_of_bijective hbij heq] at hA
  exact congrArg (fun p : divisorPairs f ↦ (p : ℕ × ℕ).1) hA.symm

/-- Every enumerable polynomial satisfies `(f.eval 0).natAbs = 1`. -/
theorem IsEnumerable.natAbs_eval_zero {f : ℤ[X]} (hf : IsEnumerable f) :
    (f.eval 0).natAbs = 1 :=
  let ⟨_, hbij, heq⟩ := hf; natAbs_eval_zero_eq_one_of_bijective hbij heq

/-- Two equivariant maps into `divisorPairs f` that agree at `1` are equal everywhere. -/
theorem equivariantMap_eq_of_apply_one_eq {f : ℤ[X]} {F F' : SpecialLinearNat → divisorPairs f}
    (heq : IsEquivariantMap f F) (heq' : IsEquivariantMap f F') (h1 : F 1 = F' 1) :
    F = F' := by
  funext A; apply Subtype.ext; rw [heq.eq_sl2Action, heq'.eq_sl2Action, h1]

/-- Uniqueness of bijective equivariant maps into `divisorPairs f`. -/
theorem bijective_equivariantMap_unique {f : ℤ[X]} {F F' : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F)
    (hbij' : Function.Bijective F') (heq' : IsEquivariantMap f F') : F = F' := by
  refine equivariantMap_eq_of_apply_one_eq heq heq' ?_
  rw [apply_one_eq_one_zero_of_bijective hbij heq, apply_one_eq_one_zero_of_bijective hbij' heq']

/-- The canonical pair map $\hat{F}_f : SL_2(\mathbb{N}_0) \to \mathbb{N}_0 \times \mathbb{N}_0$
obtained by acting on the root pair `(1, 0)`. -/
def FHat (f : ℤ[X]) (A : SpecialLinearNat) : ℕ × ℕ := sl2Action f A (1, 0)

/-- Definitional unfolding of `FHat`. -/
theorem FHat_def (f : ℤ[X]) (A : SpecialLinearNat) : FHat f A = sl2Action f A (1, 0) := by rfl

@[simp, grind =]
theorem FHat_one (f : ℤ[X]) : FHat f 1 = (1, 0) := by simp [FHat]

@[simp, grind =]
theorem FHat_genS (f : ℤ[X]) : FHat f genS = (1, 1) := by simp [FHat]

@[simp, grind =]
theorem FHat_genS_mul (f : ℤ[X]) (A : SpecialLinearNat) :
    FHat f (genS * A) = sBar (FHat f A) := by simp [FHat]

@[simp, grind =]
theorem FHat_genT_mul (f : ℤ[X]) (A : SpecialLinearNat) :
    FHat f (genT * A) = tBar f (FHat f A) := by simp [FHat]

/-- Left spine of `FHat`: `FHat f (genS ^ k) = (1, k)` for all `k : ℕ`. -/
@[simp, grind =]
theorem FHat_genS_pow (f : ℤ[X]) (k : ℕ) : FHat f (genS ^ k) = (1, k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', FHat_genS_mul, ih, sBar_mk]; ext <;> dsimp; omega

/-- When `f` is nonvanishing on `ℕ`, `FHat f A` lies in `divisorPairs f` for every `A`. -/
theorem FHat_mem_divisorPairs {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (A : SpecialLinearNat) : FHat f A ∈ divisorPairs f :=
  sl2Action_mem_divisorPairs hf A (one_zero_mem_divisorPairs f)

/-- Bundled canonical equivariant map $\hat{F}_f : SL_2(\mathbb{N}_0) \to \mathcal{D}_f$ for a
polynomial `f` nonvanishing on `ℕ`. -/
def FHatDiv (f : ℤ[X]) (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) (A : SpecialLinearNat) :
    divisorPairs f :=
  ⟨FHat f A, FHat_mem_divisorPairs hf A⟩

/-- Definitional unfolding of `FHatDiv`. -/
theorem FHatDiv_def (f : ℤ[X]) (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) (A : SpecialLinearNat) :
    FHatDiv f hf A = ⟨FHat f A, FHat_mem_divisorPairs hf A⟩ := by rfl

@[simp, grind =]
theorem FHatDiv_coe (f : ℤ[X]) (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) (A : SpecialLinearNat) :
    (FHatDiv f hf A : ℕ × ℕ) = FHat f A := by rfl

/-- Value of `FHatDiv` at `1`. -/
theorem FHatDiv_one (f : ℤ[X]) (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) :
    FHatDiv f hf 1 = ⟨(1, 0), one_zero_mem_divisorPairs f⟩ := by apply Subtype.ext; simp

/-- `FHatDiv f hf` is equivariant. -/
theorem isEquivariantMap_FHatDiv {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) :
    IsEquivariantMap f (FHatDiv f hf) := fun A ↦ by simp

/-- When `f` is nonvanishing on `ℕ` and `|f(0)| = 1`, `FHat f` intertwines `SpecialLinearNat.comp`
with `cBar f`. -/
theorem FHat_comp {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) (A : SpecialLinearNat) :
    FHat f (SpecialLinearNat.comp A) = cBar f (FHat f A) := by
  suffices ∀ w : FreeMonoid Bool,
      FHat f (SpecialLinearNat.comp (freeMonoidEquiv w)) =
        cBar f (FHat f (freeMonoidEquiv w)) by
    simpa using this (freeMonoidEquiv.symm A)
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one => ext <;> simp [hf0]
  | of_mul b w ih =>
    cases b
    · rw [map_mul, freeMonoidEquiv_of_false, map_mul, comp_genS, FHat_genT_mul, FHat_genS_mul,
        tBar_def, ih, cBar_cBar_eq (FHat_mem_divisorPairs hf _) (hf _)]
    · rw [map_mul, freeMonoidEquiv_of_true, map_mul, comp_genT, FHat_genS_mul, FHat_genT_mul,
        tBar_def, ih]
      have hm := FHat_mem_divisorPairs hf (freeMonoidEquiv w)
      have hs := sBar_mem_divisorPairs
        (cBar_mem_divisorPairs hm (fst_ne_zero_of_mem_divisorPairs hm (hf _)))
      rw [cBar_cBar_eq hs (hf _)]

/-- Right spine of `FHat`: when `f` is nonvanishing on `ℕ` and `|f(0)| = 1`,
`FHat f (genT ^ k) = ((f.eval k).natAbs, k)` for all `k : ℕ`. -/
theorem FHat_genT_pow {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) (k : ℕ) :
    FHat f (genT ^ k) = ((f.eval (k : ℤ)).natAbs, k) := by
  have hcomp : SpecialLinearNat.comp (genS ^ k) = genT ^ k := by rw [map_pow, comp_genS]
  rw [← hcomp, FHat_comp hf hf0, FHat_genS_pow, cBar_mk, Nat.div_one]

/-- Explicit evaluation of all seven nodes in the first three rows of the general $\hat{F}_f$
TikZ tree (`main.tex:724--746`) for any polynomial `f` nonvanishing on `ℕ` with `|f(0)| = 1`. -/
theorem FHat_first_three_rows {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) :
    FHat f 1 = (1, 0) ∧
      FHat f genS = (1, 1) ∧
      FHat f genT = ((f.eval 1).natAbs, 1) ∧
      FHat f (genS ^ 2) = (1, 2) ∧
      FHat f (genT * genS) =
        ((f.eval ((1 + (f.eval 1).natAbs : ℕ) : ℤ)).natAbs / (f.eval 1).natAbs,
          1 + (f.eval 1).natAbs) ∧
      FHat f (genS * genT) = ((f.eval 1).natAbs, 1 + (f.eval 1).natAbs) ∧
      FHat f (genT ^ 2) = ((f.eval 2).natAbs, 2) := by
  have hT1 : FHat f genT = ((f.eval 1).natAbs, 1) := by simpa using FHat_genT_pow hf hf0 1
  refine ⟨FHat_one f, FHat_genS f, hT1, FHat_genS_pow f 2, ?_, ?_, FHat_genT_pow hf hf0 2⟩
  · rw [FHat_genT_mul, FHat_genS, tBar_def]; simp [Nat.add_comm]
  · rw [FHat_genS_mul, hT1, sBar_mk]; simp [Nat.add_comm]

/-- Discrepancy witness for the symbolic/evaluated 3-row $\hat{F}_f$ TikZ trees
(`main.tex:704, 710, 734, 738, 740`): the right child of `genS` (`genT * genS`) evaluates
`tBar f (sBar (1, 0))` and the left child of `genT` (`genS * genT`) evaluates
`sBar (tBar f (1, 0))`, which differ on `phiPoly 0` (`(5, 3) ≠ (2, 3)`), while without `|f(0)| = 1`
(`f = X ^ 2 + 2`, nonvanishing on `ℕ`) `FHat f genT = (3, 2) ≠ (|f(1)|, 1)`. -/
theorem FHat_symbolic_tree_discrepancy :
    (∀ f : ℤ[X], FHat f (genT * genS) = tBar f (sBar (1, 0)) ∧
      FHat f (genS * genT) = sBar (tBar f (1, 0))) ∧
      FHat (phiPoly 0) (genT * genS) = (5, 3) ∧
      sBar (tBar (phiPoly 0) (1, 0)) = (2, 3) ∧
      FHat (phiPoly 0) (genT * genS) ≠ sBar (tBar (phiPoly 0) (1, 0)) ∧
      (∀ n : ℕ, ((X ^ 2 + 2 : ℤ[X]).eval (n : ℤ)) ≠ 0) ∧
      FHat (X ^ 2 + 2) genT = (3, 2) ∧
      (((X ^ 2 + 2 : ℤ[X]).eval 1).natAbs, 1) = (3, 1) ∧
      FHat (X ^ 2 + 2) genT ≠ (((X ^ 2 + 2 : ℤ[X]).eval 1).natAbs, 1) := by
  refine ⟨fun f ↦ ⟨by rw [FHat_genT_mul, ← mul_one genS, FHat_genS_mul, FHat_one],
    by rw [FHat_genS_mul, ← mul_one genT, FHat_genT_mul, FHat_one]⟩,
    ?_, ?_, ?_, fun n ↦ by simp only [eval_add, eval_pow, eval_X, eval_ofNat]; positivity,
      ?_, ?_, ?_⟩
  · simp [FHat_genT_mul, tBar_def]
  · simp [tBar_def]
  · simp [FHat_genT_mul, tBar_def]
  · rw [← mul_one genT, FHat_genT_mul, FHat_one, tBar_def]; simp
  · simp
  · rw [← mul_one genT, FHat_genT_mul, FHat_one, tBar_def]; simp

/-- Every bijective equivariant map `F : SpecialLinearNat → divisorPairs f` equals `FHatDiv`. -/
theorem eq_FHatDiv_of_bijective {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F) :
    F = FHatDiv f (eval_ne_zero_of_bijective hbij heq) := by
  refine equivariantMap_eq_of_apply_one_eq heq (isEquivariantMap_FHatDiv _) ?_
  rw [apply_one_eq_one_zero_of_bijective hbij heq, FHatDiv_one]

/-- Every bijective equivariant map `F` intertwines `SpecialLinearNat.comp` with `cBar f`. -/
theorem map_comp_eq_cBar_of_bijective {f : ℤ[X]} {F : SpecialLinearNat → divisorPairs f}
    (hbij : Function.Bijective F) (heq : IsEquivariantMap f F) (A : SpecialLinearNat) :
    (F (SpecialLinearNat.comp A) : ℕ × ℕ) = cBar f (F A : ℕ × ℕ) := by
  rw [eq_FHatDiv_of_bijective hbij heq, FHatDiv_coe, FHatDiv_coe]
  exact FHat_comp (eval_ne_zero_of_bijective hbij heq)
    (natAbs_eval_zero_eq_one_of_bijective hbij heq) A

/-- A polynomial `f` nonvanishing on `ℕ` is enumerable if and only if `FHatDiv f hf` is
bijective. -/
theorem isEnumerable_iff_bijective_FHatDiv {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) :
    IsEnumerable f ↔ Function.Bijective (FHatDiv f hf) := by
  constructor
  · rintro ⟨F, hbij, heq⟩
    have hF : F = FHatDiv f hf := by
      refine equivariantMap_eq_of_apply_one_eq heq (isEquivariantMap_FHatDiv hf) ?_
      rw [apply_one_eq_one_zero_of_bijective hbij heq, FHatDiv_one]
    rwa [← hF]
  · exact fun hbij ↦ ⟨FHatDiv f hf, hbij, isEquivariantMap_FHatDiv hf⟩

@[simp, grind =]
theorem divisorPairs_neg (f : ℤ[X]) : divisorPairs (-f) = divisorPairs f := by
  ext p; simp

@[simp, grind =]
theorem cBar_neg (f : ℤ[X]) (p : ℕ × ℕ) : cBar (-f) p = cBar f p := by
  ext <;> simp

@[simp, grind =]
theorem tBar_neg (f : ℤ[X]) (p : ℕ × ℕ) : tBar (-f) p = tBar f p := by
  ext <;> simp

@[simp, grind =]
theorem sl2Action_neg (f : ℤ[X]) (A : SpecialLinearNat) (p : ℕ × ℕ) :
    sl2Action (-f) A p = sl2Action f A p := by
  have ht : tBar (-f) = tBar f := _root_.funext fun q ↦ tBar_neg f q
  simp [sl2Action_def, ht]

@[simp, grind =]
theorem FHat_neg_apply (f : ℤ[X]) (A : SpecialLinearNat) : FHat (-f) A = FHat f A := by
  simp [FHat_def]

/-- Sign invariance of `FHat`: `FHat (-f) = FHat f` for every `f : ℤ[X]`. -/
theorem FHat_neg (f : ℤ[X]) : FHat (-f) = FHat f := _root_.funext fun A ↦ FHat_neg_apply f A

/-- Sign invariance of enumerability: `-f` is enumerable if and only if `f` is enumerable. -/
@[simp, grind =]
theorem isEnumerable_neg_iff (f : ℤ[X]) : IsEnumerable (-f) ↔ IsEnumerable f := by
  have transfer : ∀ g : ℤ[X], IsEnumerable g → IsEnumerable (-g) := fun g hg ↦ by
    have hg_ne := hg.eval_ne_zero
    have hneg_ne : ∀ n : ℕ, (-g).eval (n : ℤ) ≠ 0 := fun n ↦ by simp [hg_ne n]
    have hbij := (isEnumerable_iff_bijective_FHatDiv hg_ne).mp hg
    rw [isEnumerable_iff_bijective_FHatDiv hneg_ne]
    refine ⟨fun A B hAB ↦ hbij.1 (Subtype.ext (by simpa using congrArg Subtype.val hAB)), ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨A, hA⟩ := hbij.2 ⟨p, by simpa using hp⟩
    exact ⟨A, Subtype.ext (by simpa using congrArg Subtype.val hA)⟩
  exact ⟨fun h ↦ by simpa using transfer (-f) h, transfer f⟩

end EnumerableAndFHat

end Papers.arxiv_2405_03552
