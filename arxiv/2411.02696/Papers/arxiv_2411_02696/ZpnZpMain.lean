module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02696.Defs
public import Papers.arxiv_2411_02696.PHomogeneous
public import Papers.arxiv_2411_02696.PHomogeneousTiles
public import Papers.arxiv_2411_02696.Preliminaries
public import Papers.arxiv_2411_02696.ZpnZpFourier

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Structural Characterization of Tiles in $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$

This module completes the formalization of Section 4.2 and Theorem `\label{main2}` of
Fan–Kadir–Li (2024), `arXiv:2411.02696v1`, under standard Lean axioms only:

* Proposition `\label{case t-1}` (`isPHomogeneousWith_image_fst_of_card_prodBranchSet_eq`): when
  $|\mathcal{I}_\Omega| = t$, the first-coordinate projection $\pi_1(\Omega)$ is $p$-homogeneous
  of cardinality $p^t$.
* Proposition `\label{prop4.6}` (`isPHomogeneousWith_prodSlice_of_gammaOmega_eq`): when
  $|\mathcal{I}_\Omega| = t - 1$ and $\gamma_\Omega = n$, every slice $\Omega_b$ is
  $p$-homogeneous of cardinality $p^{t-1}$ with branched level set $n - 1 - \mathcal{I}_\Omega$.
* Proposition `\label{prop4.7}` (`isPHomogeneousWith_tiltedSet_of_gammaOmega_lt`): when
  $|\mathcal{I}_\Omega| = t - 1$ and $\gamma_\Omega < n$ (for all $1 \le t \le n$), the tilted
  image $\widetilde{\Omega}$ has cardinality $p^t$, no multiset duplicates, and is
  $p$-homogeneous with branched level set $n - 1 - (\mathcal{I}_\Omega \cup \{\gamma_\Omega\})$.
* Repaired Lemma `\label{lem4.9}` (`isPHomogeneousWith_congrSlice_of_gammaOmega_lt`): when
  $|\mathcal{I}_\Omega| = t - 1$ and $\gamma_\Omega < n$, every congruent slice $\Omega_{x,y}$
  modulo $p^{n - \gamma_\Omega}$ (repaired from the printed modulus $p^{n - \gamma_\Omega - 1}$)
  is $p$-homogeneous with branched level set
  $n - 1 - \{i \in \mathcal{I}_\Omega : i < \gamma_\Omega\}$.
* Repaired Theorem `\label{main2}` (`main2_part1`, `main2_part2`, `main2_part3`, `main2`, and
  `main2_trichotomy`): the full three-case structural classification of tiles in
  $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ with the repaired off-branch range
  $\{0, \dots, n - 1\} \setminus \mathcal{I}_\Omega$ and repaired slice modulus $p^{n - j_0}$.
-/

public section

namespace Papers.arxiv_2411_02696

open scoped BigOperators

section Helpers

private lemma zmodAddEquiv_natCast_apply {M : ℕ} [NeZero M] (a : ℕ) (c : ZMod M) :
    AddChar.zmodAddEquiv (a : ZMod M) c =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (c.val : ℂ) / (M : ℂ))) := by
  have hc_cast : ((c.val : ℤ) : ZMod M) = c := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz : AddChar.zmod M ((a : ℤ) : ZMod M) ((c.val : ℤ) : ZMod M) =
      Circle.exp (2 * Real.pi * (((a : ℤ) : ℝ) * ((c.val : ℤ) : ℝ) / (M : ℝ))) :=
    AddChar.zmod_intCast M a c.val
  have hcoe : (AddChar.zmodAddEquiv (a : ZMod M)) c =
      (AddChar.zmod M ((a : ℤ) : ZMod M) ((c.val : ℤ) : ZMod M) : ℂ) := by
    rw [AddChar.zmodAddEquiv_apply, Int.cast_natCast, hc_cast]
    rfl
  rw [hcoe, hz, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma zmodAddEquiv_apply_eq_cexp' {M : ℕ} [NeZero M] (a b : ZMod M) :
    AddChar.zmodAddEquiv a b =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (M : ℂ)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [zmodAddEquiv_natCast_apply]
  congr 1
  push_cast
  ring

private lemma cexp_mul_nat_eq_primRootExp_pow' (m k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) = primRootExp m ^ k := by
  rw [primRootExp_def, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma cexp_nat_eq_primRootExp_pow_val' (m : ℕ) [NeZero m] (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
      primRootExp m ^ (k : ZMod m).val := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hk_decomp : (k : ℂ) = ((k : ZMod m).val : ℂ) + (m : ℂ) * ((k / m : ℕ) : ℂ) := by
    have hnat : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
    rw [ZMod.val_natCast (n := m) k]
    exact_mod_cast hnat
  rw [hk_decomp, mul_add, add_div, Complex.exp_add, cexp_mul_nat_eq_primRootExp_pow',
    show 2 * Real.pi * Complex.I * ((m : ℂ) * ((k / m : ℕ) : ℂ)) / (m : ℂ) =
      (((k / m : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [Int.cast_natCast]
      field_simp [hm_ne],
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zmodAddEquiv_eq_primRootExp_mul {M : ℕ} [NeZero M] (a b : ZMod M) :
    AddChar.zmodAddEquiv a b = primRootExp M ^ (a * b).val := by
  rw [zmodAddEquiv_apply_eq_cexp', cexp_nat_eq_primRootExp_pow_val']
  congr 2
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma cexp_div_pow_sub_eq_zmodAddEquiv {p n i : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (hi : i < n) (c : ZMod (p ^ n)) :
    Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ (n - i) : ℕ)) =
      AddChar.zmodAddEquiv ((p ^ i : ℕ) : ZMod (p ^ n)) c := by
  rw [zmodAddEquiv_natCast_apply]
  congr 1
  have hpn : ((p ^ n : ℕ) : ℂ) = ((p ^ i : ℕ) : ℂ) * ((p ^ (n - i) : ℕ) : ℂ) := by
    exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hi.le] : p ^ n = p ^ i * p ^ (n - i))
  have hpi_ne : ((p ^ i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero i hp.ne_zero)
  rw [hpn]
  field_simp [hpi_ne]

private lemma prodChar_zp_eq_primRootExp' {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hn : 1 ≤ n) (d x : ZMod (p ^ n) × ZMod p) :
    prodChar (p ^ n) p d x = primRootExp (p ^ n) ^ (zpInnerProd p n x d).val := by
  rw [prodChar_apply, zmodAddEquiv_apply_eq_cexp', zmodAddEquiv_apply_eq_cexp']
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpn_mul : ((p ^ n : ℕ) : ℂ) = ((p ^ (n - 1) : ℕ) : ℂ) * (p : ℂ) := by
    exact_mod_cast (by rw [← pow_succ, Nat.sub_add_cancel hn] : p ^ n = p ^ (n - 1) * p)
  have hp1_ne : ((p ^ (n - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero (n - 1) (NeZero.ne p))
  have hdiv : 2 * Real.pi * Complex.I * ((d.2.val * x.2.val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((p ^ (n - 1) * x.2.val * d.2.val : ℕ) : ℂ) /
        ((p ^ n : ℕ) : ℂ) := by
    rw [hpn_mul]
    push_cast
    field_simp [hp_ne, hp1_ne]
  rw [hdiv, ← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add,
    cexp_nat_eq_primRootExp_pow_val' (p ^ n)]
  congr 2
  rw [zpInnerProd_apply]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

private lemma mul_tiltMap_eq_zpInnerProd_at {p n γ : ℕ} (hγ : γ < n) (α : ZMod p)
    (z : ZMod (p ^ n) × ZMod p) :
    ((p ^ γ : ℕ) : ZMod (p ^ n)) * tiltMap p n γ α z =
      zpInnerProd p n z (((p ^ γ : ℕ) : ZMod (p ^ n)), α) := by
  simp only [tiltMap_apply, zpInnerProd_apply, mul_add]
  have hexp : γ + (n - γ - 1) = n - 1 := by omega
  have hp_mul : ((p ^ γ : ℕ) : ZMod (p ^ n)) * ((α.val : ZMod (p ^ n)) *
      (z.2.val : ZMod (p ^ n)) * ((p ^ (n - γ - 1) : ℕ) : ZMod (p ^ n))) =
      ((p ^ (n - 1) * z.2.val * α.val : ℕ) : ZMod (p ^ n)) := by
    push_cast
    rw [mul_assoc, mul_left_comm ((p : ZMod (p ^ n)) ^ γ),
      mul_left_comm ((p : ZMod (p ^ n)) ^ γ), ← pow_add, hexp]
    ring
  rw [hp_mul, mul_comm z.1]

private lemma mul_tiltMap_eq_zpInnerProd_gt {p n γ j : ℕ} (hγ : γ < n) (hj : γ < j)
    (α : ZMod p) (z : ZMod (p ^ n) × ZMod p) :
    ((p ^ j : ℕ) : ZMod (p ^ n)) * tiltMap p n γ α z =
      zpInnerProd p n z (((p ^ j : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) := by
  simp only [tiltMap_apply, zpInnerProd_apply, mul_add, ZMod.val_zero, mul_zero,
    Nat.cast_zero, add_zero]
  have hp_zero : ((p ^ j : ℕ) : ZMod (p ^ n)) *
      ((p ^ (n - γ - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  have hp_term : ((p ^ j : ℕ) : ZMod (p ^ n)) * ((α.val : ZMod (p ^ n)) *
      (z.2.val : ZMod (p ^ n)) * ((p ^ (n - γ - 1) : ℕ) : ZMod (p ^ n))) = 0 := by
    calc ((p ^ j : ℕ) : ZMod (p ^ n)) * ((α.val : ZMod (p ^ n)) *
          (z.2.val : ZMod (p ^ n)) * ((p ^ (n - γ - 1) : ℕ) : ZMod (p ^ n)))
        = (α.val : ZMod (p ^ n)) * (z.2.val : ZMod (p ^ n)) *
            (((p ^ j : ℕ) : ZMod (p ^ n)) * ((p ^ (n - γ - 1) : ℕ) : ZMod (p ^ n))) := by ring
      _ = (α.val : ZMod (p ^ n)) * (z.2.val : ZMod (p ^ n)) * 0 := by rw [hp_zero]
      _ = 0 := mul_zero _
  rw [hp_term, add_zero, mul_comm z.1]

end Helpers

section ZpnZpStructure

/-- Proposition `\label{case t-1}` (generalized without assuming a tiling complement or bounds
`1 ≤ n`, `1 ≤ t ≤ n`): if `Ω ⊆ ZMod (p ^ n) × ZMod p` has `Ω.card = p ^ t` and
`(prodBranchSet p n p Ω).card = t`, then `Ω.image Prod.fst` has cardinality `p ^ t` and is
`p`-homogeneous with branched level set `(prodBranchSet p n p Ω).image fun i ↦ n - 1 - i`. -/
theorem isPHomogeneousWith_image_fst_of_card_prodBranchSet_eq {p n t : ℕ}
    [NeZero (p ^ n)] [NeZero p] (hp : p.Prime)
    {Ω : Finset (ZMod (p ^ n) × ZMod p)}
    (hcard : Ω.card = p ^ t) (hI : (prodBranchSet p n p Ω).card = t) :
    (Ω.image Prod.fst).card = p ^ t ∧
      IsPHomogeneousWith p n (Ω.image Prod.fst)
        ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i) := by
  let I := prodBranchSet p n p Ω
  let C : Multiset (ZMod (p ^ n)) := Ω.val.map Prod.fst
  have hCne : C ≠ 0 := Multiset.card_pos.mp (by simpa [C, hcard] using pow_pos hp.pos t)
  have hCcard : C.card ≤ p ^ t := by simp [C, hcard]
  let J : Finset ℕ := I.image fun i ↦ n - i
  have hJsub : J ⊆ Finset.Icc 1 n := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < n := (mem_prodBranchSet_iff.mp hi).1
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n i⟩
  have hJcard : J.card = t := by
    rw [Finset.card_image_of_injOn, hI]
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < n := (mem_prodBranchSet_iff.mp hi₁).1
    have h2 : i₂ < n := (mem_prodBranchSet_iff.mp hi₂).1
    dsimp only at heq
    omega
  have hvan : ∀ j ∈ J,
      (C.map fun c ↦
        Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ j : ℕ))).sum = 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < n := (mem_prodBranchSet_iff.mp hi).1
    have hi_zero := mem_prodZeroSet_iff.mp (mem_prodBranchSet_iff.mp hi).2
    rw [indicatorFourier_def] at hi_zero
    have hsum : (C.map fun c ↦
          Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ (n - i) : ℕ))).sum =
        ∑ z ∈ Ω, prodChar (p ^ n) p (((p ^ i : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) z := by
      simp only [C, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [cexp_div_pow_sub_eq_zmodAddEquiv hp hi_lt z.1]
      rw [prodChar_apply, map_zero, AddChar.zero_apply, mul_one]
    exact hsum.trans hi_zero
  obtain ⟨hC_eq, hC_nodup, hhom⟩ :=
    multiset_isPHomogeneousWith_of_sum_exp_eq_zero hp C hCne hCcard hJsub hJcard hvan
  have hC_finset : C.toFinset = Ω.image Prod.fst := by
    ext x
    simp [C]
  have himg_eq : J.image (· - 1) = I.image fun i ↦ n - 1 - i := by
    ext x
    simp only [J, Finset.mem_image]
    constructor
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (Nat.sub_right_comm n i 1).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨n - i, ⟨i, hi, rfl⟩, Nat.sub_right_comm n i 1⟩
  have hcard_fst : (Ω.image Prod.fst).card = p ^ t := by
    rw [← hC_finset, Multiset.toFinset_card_of_nodup hC_nodup, hC_eq]
  rw [hC_finset, himg_eq] at hhom
  exact ⟨hcard_fst, hhom⟩

/-- Proposition `\label{prop4.6}`: if `(Ω, T)` is a tiling pair in `ZMod (p ^ n) × ZMod p` with
`Ω.card = p ^ t` (`1 ≤ t ≤ n`), `(prodBranchSet p n p Ω).card = t - 1`, and
`gammaOmega p n Ω = n`, then every horizontal slice `prodSlice Ω b` has cardinality `p ^ (t - 1)`
and is `p`-homogeneous with branched level set `(prodBranchSet p n p Ω).image fun i ↦ n - 1 - i`.
-/
theorem isPHomogeneousWith_prodSlice_of_gammaOmega_eq {p n t : ℕ}
    [NeZero (p ^ n)] [NeZero p] (hp : p.Prime) (hn : 1 ≤ n)
    {Ω T : Finset (ZMod (p ^ n) × ZMod p)} (hTil : IsTilingPair Ω T)
    (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) (hgam : gammaOmega p n Ω = n) :
    ∀ b : ZMod p, (prodSlice Ω b).card = p ^ (t - 1) ∧
      IsPHomogeneousWith p n (prodSlice Ω b)
        ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i) := by
  have : Fact p.Prime := ⟨hp⟩
  have h01 : ((0 : ZMod (p ^ n)), (1 : ZMod p)) ∈ prodZeroSet Ω := by
    have hmem := gammaOmega_mem_gammaCandidates hp hn hTil hcard ht1 htn hI
    rw [hgam, mem_gammaCandidates_iff] at hmem
    rcases hmem.2.2 with ⟨b₀, hb₀, h0b₀⟩
    rw [ZMod.natCast_self] at h0b₀
    let c : ZMod p := b₀⁻¹
    have hb₀' : b₀ ≠ 0 := by simpa using hb₀
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      exact inv_ne_zero hb₀'
    have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦
      hc_ne (by rw [← ZMod.natCast_zmod_val c, h, Nat.cast_zero])
    have hc_cop_p : c.val.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        absurd (Nat.le_of_dvd hc_pos hdvd) (ZMod.val_lt c).not_ge).symm
    have hsmul := prodZeroSet_zsmul (r := (c.val : ℤ))
      (Int.isCoprime_iff_nat_coprime.mpr (hc_cop_p.pow_right n))
      (Int.isCoprime_iff_nat_coprime.mpr hc_cop_p) h0b₀
    simpa [c, mul_zero, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hb₀'] using hsmul
  let I := prodBranchSet p n p Ω
  let K : Finset ℕ := I.image fun i ↦ n - 1 - i
  have hK_sub : K ⊆ Finset.range n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    have hi_lt : i < n := (mem_prodBranchSet_iff.mp hi).1
    exact Finset.mem_range.mpr (by omega)
  have hK_card : K.card = t - 1 := by
    rw [Finset.card_image_of_injOn, hI]
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < n := (mem_prodBranchSet_iff.mp hi₁).1
    have h2 : i₂ < n := (mem_prodBranchSet_iff.mp hi₂).1
    dsimp only at heq
    omega
  let T₀ : Finset (ZMod (p ^ n)) := dualDigitTile p n K
  let Tprod : Finset (ZMod (p ^ n) × ZMod p) := T₀.image fun x ↦ (x, (0 : ZMod p))
  have hT₀_card : T₀.card = p ^ (n - (t - 1)) := by
    dsimp only [T₀]
    rw [card_dualDigitTile hp hK_sub, hK_card]
  have hTprod_inj : Function.Injective (fun x : ZMod (p ^ n) ↦ (x, (0 : ZMod p))) :=
    fun _ _ h ↦ congrArg Prod.fst h
  have hTprod_card : Tprod.card = p ^ (n - (t - 1)) := by
    dsimp only [Tprod]
    rw [Finset.card_image_of_injective _ hTprod_inj, hT₀_card]
  have hmem_Tprod : ∀ d : ZMod (p ^ n) × ZMod p,
      d ∈ prodZeroSet Tprod ↔ d.1 ∈ zmodZeroSet T₀ := fun d ↦ by
    rw [mem_prodZeroSet_iff, mem_zmodZeroSet_iff, indicatorFourier_def, indicatorFourier_def]
    dsimp only [Tprod]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hTprod_inj h)]
    simp [prodChar_apply]
  have hTilProd : IsTilingPair Ω Tprod := by
    refine isTilingPair_iff_card_and_prodZeroSet_union.mpr ⟨?_, ?_⟩
    · rw [hcard, hTprod_card, ← pow_add, ← pow_succ]
      congr 1
      omega
    · ext u
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hu h0
        subst h0
        rcases hu with hΩ | hT
        · have hz := mem_prodZeroSet_iff.mp hΩ
          simp only [indicatorFourier_def, prodChar_zero, one_apply, Finset.sum_const,
            nsmul_eq_mul, mul_one, hcard, Nat.cast_pow, pow_eq_zero_iff', Nat.cast_eq_zero] at hz
          exact hp.ne_zero hz.1
        · have hz := mem_prodZeroSet_iff.mp hT
          simp only [indicatorFourier_def, prodChar_zero, one_apply, Finset.sum_const,
            nsmul_eq_mul, mul_one, hTprod_card, Nat.cast_pow, pow_eq_zero_iff',
            Nat.cast_eq_zero] at hz
          exact hp.ne_zero hz.1
      · intro hu
        rcases zpSim_normal_form hp hn u with rfl | hsim | ⟨i, hi_lt, c, hsim⟩
        · exact absurd rfl hu
        · rcases zpSim_iff.mp hsim with ⟨r, rfl⟩
          exact Or.inl ((prodZeroSet_zpUnitSmul_iff hn r _).mpr h01)
        · rcases zpSim_iff.mp hsim with ⟨r, rfl⟩
          rw [prodZeroSet_zpUnitSmul_iff hn r, prodZeroSet_zpUnitSmul_iff hn r]
          by_cases hiI : i ∈ I
          · exact Or.inl (mem_prodZeroSet_of_lt_gammaOmega hp hn hTil hcard ht1 htn hI hiI
              (by omega) c)
          · right
            rw [hmem_Tprod]
            let j := n - 1 - i
            have hj_sdiff : j ∈ Finset.range n \ K := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hjK ↦ ?_⟩
              rcases Finset.mem_image.mp hjK with ⟨i', hi', heq⟩
              have hi'_lt : i' < n := (mem_prodBranchSet_iff.mp hi').1
              have hii' : i = i' := by omega
              exact hiI (hii' ▸ hi')
            have hz := mem_zmodZeroSet_dualDigitTile hp K hj_sdiff
            rwa [show n - 1 - j = i by omega] at hz
  have hTilSlice : ∀ b : ZMod p, IsTilingPair (prodSlice Ω b) T₀ := by
    intro b
    rw [isTilingPair_iff_existsUnique]
    intro x
    obtain ⟨⟨a, t'⟩, ⟨hat', hsum⟩, huniq⟩ := (isTilingPair_iff_existsUnique.mp hTilProd) (x, b)
    rcases Finset.mem_product.mp hat' with ⟨haΩ, ht'T⟩
    rcases Finset.mem_image.mp ht'T with ⟨t₀, ht₀, rfl⟩
    have ha2 : a.2 = b := by
      have h2 := congrArg Prod.snd hsum
      simpa using h2
    have ha1 : a.1 + t₀ = x := by
      have h1 := congrArg Prod.fst hsum
      simpa using h1
    have ha_slice : a.1 ∈ prodSlice Ω b := mem_prodSlice_iff.mpr (by rw [← ha2]; exact haΩ)
    refine ⟨(a.1, t₀), ⟨Finset.mem_product.mpr ⟨ha_slice, ht₀⟩, ha1⟩, ?_⟩
    rintro ⟨x₁, t₁⟩ ⟨hxt, hsum₁⟩
    rcases Finset.mem_product.mp hxt with ⟨hx₁, ht₁⟩
    have heq := huniq ((x₁, b), (t₁, (0 : ZMod p)))
      ⟨Finset.mem_product.mpr ⟨mem_prodSlice_iff.mp hx₁, Finset.mem_image_of_mem _ ht₁⟩,
        Prod.ext hsum₁ (add_zero b)⟩
    have hfst_eq := congrArg Prod.fst (Prod.ext_iff.mp heq).1
    have hsnd_eq := congrArg Prod.fst (Prod.ext_iff.mp heq).2
    exact Prod.ext hfst_eq hsnd_eq
  intro b
  have hTb := hTilSlice b
  have hcard_b : (prodSlice Ω b).card = p ^ (t - 1) := by
    have hmul := hTb.card_mul_card
    rw [hT₀_card, ZMod.card] at hmul
    have hpow : p ^ (t - 1) * p ^ (n - (t - 1)) = (prodSlice Ω b).card * p ^ (n - (t - 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega), hmul]
    exact (mul_right_cancel₀ (pow_ne_zero _ hp.ne_zero) hpow).symm
  have hI_sub : I ⊆ Finset.range n :=
    fun i hi ↦ Finset.mem_range.mpr (mem_prodBranchSet_iff.mp hi).1
  have hzero_b : ∀ i ∈ I, ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (prodSlice Ω b) := by
    intro i hi
    have hi_lt : i < n := (mem_prodBranchSet_iff.mp hi).1
    exact zmodZeroSet_prodSlice_of_forall
      (fun s ↦ mem_prodZeroSet_of_lt_gammaOmega hp hn hTil hcard ht1 htn hI hi (by omega) s) b
  exact isPHomogeneousWith_of_branchSet_card_eq hp hTb.nonempty_left hcard_b.le hI_sub hI hzero_b

/-- Proposition `\label{prop4.7}` (generalized to `1 ≤ t ≤ n`): if `(Ω, T)` is a tiling pair
in `ZMod (p ^ n) × ZMod p` with `Ω.card = p ^ t` (`1 ≤ t ≤ n`), `(prodBranchSet p n p Ω).card =
t - 1`, `gammaOmega p n Ω < n`, and `((p ^ gammaOmega p n Ω, α) ∈ prodZeroSet Ω)`, then
`tiltedSet p n (gammaOmega p n Ω) α Ω` has cardinality `p ^ t`, `tiltedMultiset` is duplicate-free,
and `tiltedSet` is `p`-homogeneous with branched level set
`(insert (gammaOmega p n Ω) (prodBranchSet p n p Ω)).image fun i ↦ n - 1 - i`. -/
theorem isPHomogeneousWith_tiltedSet_of_gammaOmega_lt {p n t : ℕ}
    [NeZero (p ^ n)] [NeZero p] (hp : p.Prime) (hn : 1 ≤ n)
    {Ω T : Finset (ZMod (p ^ n) × ZMod p)} (hTil : IsTilingPair Ω T)
    (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) (hgam : gammaOmega p n Ω < n)
    {α : ZMod p} (hα : (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), α) ∈ prodZeroSet Ω) :
    (tiltedSet p n (gammaOmega p n Ω) α Ω).card = p ^ t ∧
      (tiltedMultiset p n (gammaOmega p n Ω) α Ω).Nodup ∧
      IsPHomogeneousWith p n (tiltedSet p n (gammaOmega p n Ω) α Ω)
        ((insert (gammaOmega p n Ω) (prodBranchSet p n p Ω)).image fun i ↦ n - 1 - i) := by
  let γ := gammaOmega p n Ω
  let I := prodBranchSet p n p Ω
  let I' := insert γ I
  have hmem_cand := gammaOmega_mem_gammaCandidates hp hn hTil hcard ht1 htn hI
  have hγ_notI : γ ∉ I := (mem_gammaCandidates_iff.mp hmem_cand).2.1
  have hI'_sub : I' ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiI
    · exact Finset.mem_range.mpr hgam
    · exact Finset.mem_range.mpr (mem_prodBranchSet_iff.mp hiI).1
  have hI'_card : I'.card = t := by
    rw [Finset.card_insert_of_notMem hγ_notI, hI]
    omega
  let C : Multiset (ZMod (p ^ n)) := tiltedMultiset p n γ α Ω
  have hC_card_eq : C.card = p ^ t := by
    simp [C, tiltedMultiset_def, hcard]
  have hCne : C ≠ 0 := Multiset.card_pos.mp (by rw [hC_card_eq]; exact pow_pos hp.pos t)
  let J : Finset ℕ := I'.image fun j ↦ n - j
  have hJsub : J ⊆ Finset.Icc 1 n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj_lt : j < n := Finset.mem_range.mp (hI'_sub hj)
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n j⟩
  have hJcard : J.card = t := by
    rw [Finset.card_image_of_injOn, hI'_card]
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ < n := Finset.mem_range.mp (hI'_sub hj₁)
    have h2 : j₂ < n := Finset.mem_range.mp (hI'_sub hj₂)
    dsimp only at heq
    omega
  have hvan : ∀ k ∈ J,
      (C.map fun c ↦
        Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ k : ℕ))).sum = 0 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj_lt : j < n := Finset.mem_range.mp (hI'_sub hj)
    have hsum_eq : (C.map fun c ↦
          Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (p ^ (n - j) : ℕ))).sum =
        ∑ z ∈ Ω, AddChar.zmodAddEquiv ((p ^ j : ℕ) : ZMod (p ^ n)) (tiltMap p n γ α z) := by
      simp only [C, tiltedMultiset_def, Multiset.map_map, Function.comp_def,
        ← Finset.sum_eq_multiset_sum]
      exact Finset.sum_congr rfl fun z _ ↦ cexp_div_pow_sub_eq_zmodAddEquiv hp hj_lt _
    rw [hsum_eq]
    rcases lt_trichotomy j γ with hjγ | rfl | hjγ
    · have hjI : j ∈ I := (Finset.mem_insert.mp hj).resolve_left hjγ.ne
      have hslice_zero : ∀ b : ZMod p,
          ((p ^ j : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (prodSlice Ω b) :=
        zmodZeroSet_prodSlice_of_forall fun b ↦
          mem_prodZeroSet_of_lt_gammaOmega hp hn hTil hcard ht1 htn hI hjI hjγ b
      let χ := AddChar.zmodAddEquiv ((p ^ j : ℕ) : ZMod (p ^ n))
      have hpart : ∑ z ∈ Ω, χ (tiltMap p n γ α z) =
          ∑ b : ZMod p, ∑ z ∈ Ω with z.2 = b, χ (tiltMap p n γ α z) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp [eq_comm]
      rw [hpart]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      let c_b : ZMod (p ^ n) :=
        (α.val : ZMod (p ^ n)) * (b.val : ZMod (p ^ n)) *
          ((p ^ (n - γ - 1) : ℕ) : ZMod (p ^ n))
      have hinj : Set.InjOn Prod.fst (Ω.filter (fun z : ZMod (p ^ n) × ZMod p ↦ z.2 = b) :
          Set (ZMod (p ^ n) × ZMod p)) := by
        rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
      have hslice_sum : ∑ z ∈ Ω with z.2 = b, χ (tiltMap p n γ α z) =
          (∑ x ∈ prodSlice Ω b, χ x) * χ c_b := by
        rw [prodSlice_def, Finset.sum_mul, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzb : z.2 = b := (Finset.mem_filter.mp hz).2
        rw [tiltMap_apply, hzb, χ.map_add_eq_mul]
      have hz_b := mem_zmodZeroSet_iff.mp (hslice_zero b)
      rw [indicatorFourier_def] at hz_b
      rw [hslice_sum, hz_b, zero_mul]
    · have hprod : ∀ z ∈ Ω,
          AddChar.zmodAddEquiv ((p ^ γ : ℕ) : ZMod (p ^ n)) (tiltMap p n γ α z) =
            prodChar (p ^ n) p (((p ^ γ : ℕ) : ZMod (p ^ n)), α) z := fun z _ ↦ by
        rw [zmodAddEquiv_eq_primRootExp_mul, mul_tiltMap_eq_zpInnerProd_at hgam α z,
          prodChar_zp_eq_primRootExp' hn]
      rw [Finset.sum_congr rfl hprod]
      rw [mem_prodZeroSet_iff, indicatorFourier_def] at hα
      exact hα
    · have hjI : j ∈ I := (Finset.mem_insert.mp hj).resolve_left hjγ.ne'
      have hprod : ∀ z ∈ Ω,
          AddChar.zmodAddEquiv ((p ^ j : ℕ) : ZMod (p ^ n)) (tiltMap p n γ α z) =
            prodChar (p ^ n) p (((p ^ j : ℕ) : ZMod (p ^ n)), (0 : ZMod p)) z := fun z _ ↦ by
        rw [zmodAddEquiv_eq_primRootExp_mul, mul_tiltMap_eq_zpInnerProd_gt hgam hjγ α z,
          prodChar_zp_eq_primRootExp' hn]
      rw [Finset.sum_congr rfl hprod]
      have hj_zero := (mem_prodBranchSet_iff.mp hjI).2
      rw [mem_prodZeroSet_iff, indicatorFourier_def] at hj_zero
      exact hj_zero
  obtain ⟨hC_eq, hC_nodup, hhom⟩ :=
    multiset_isPHomogeneousWith_of_sum_exp_eq_zero hp C hCne hC_card_eq.le hJsub hJcard hvan
  have hC_finset : C.toFinset = tiltedSet p n γ α Ω := by
    ext z
    simp [C, tiltedMultiset_def, tiltedSet_def]
  have himg_eq : J.image (· - 1) = I'.image fun i ↦ n - 1 - i := by
    ext x
    simp only [J, Finset.mem_image]
    constructor
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (Nat.sub_right_comm n i 1).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨n - i, ⟨i, hi, rfl⟩, Nat.sub_right_comm n i 1⟩
  have hcard_tilt : (tiltedSet p n γ α Ω).card = p ^ t := by
    rw [← hC_finset, Multiset.toFinset_card_of_nodup hC_nodup, hC_eq]
  rw [hC_finset, himg_eq] at hhom
  exact ⟨hcard_tilt, hC_nodup, hhom⟩

/-- Repaired Lemma `\label{lem4.9}`: if `(Ω, T)` is a tiling pair in `ZMod (p ^ n) × ZMod p`
with `Ω.card = p ^ t` (`1 ≤ t ≤ n`), `(prodBranchSet p n p Ω).card = t - 1`, and
`gammaOmega p n Ω < n`, then for every `(x, y) ∈ Ω`, the congruent slice
`congrSlice p n (gammaOmega p n Ω) Ω x y` (modulo `p ^ (n - gammaOmega p n Ω)`) has cardinality
`p ^ ((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).card` and is `p`-homogeneous with
branched level set
`((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).image fun i ↦ n - 1 - i`. -/
theorem isPHomogeneousWith_congrSlice_of_gammaOmega_lt {p n t : ℕ}
    [NeZero (p ^ n)] [NeZero p] (hp : p.Prime) (hn : 1 ≤ n)
    {Ω T : Finset (ZMod (p ^ n) × ZMod p)} (hTil : IsTilingPair Ω T)
    (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) (hgam : gammaOmega p n Ω < n) :
    ∀ x y, (x, y) ∈ Ω →
      (congrSlice p n (gammaOmega p n Ω) Ω x y).card =
        p ^ ((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).card ∧
        IsPHomogeneousWith p n (congrSlice p n (gammaOmega p n Ω) Ω x y)
          (((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).image fun i ↦ n - 1 - i) := by
  let γ := gammaOmega p n Ω
  let I := prodBranchSet p n p Ω
  let S := I.filter (· < γ)
  have hmem := gammaOmega_mem_gammaCandidates hp hn hTil hcard ht1 htn hI
  rcases (mem_gammaCandidates_iff.mp hmem).2.2 with ⟨α, _, hα⟩
  obtain ⟨htilt_card, _, htilt_hom⟩ :=
    isPHomogeneousWith_tiltedSet_of_gammaOmega_lt hp hn hTil hcard ht1 htn hI hgam hα
  have htilt_inj : Set.InjOn (tiltMap p n γ α) Ω := by
    rw [← Finset.card_image_iff, ← tiltedSet_def, htilt_card, hcard]
  have hS_sub : S ⊆ Finset.range n := fun i hi ↦
    Finset.mem_range.mpr (mem_prodBranchSet_iff.mp (Finset.mem_filter.mp hi).1).1
  intro x y hxy
  have hcard_le : (congrSlice p n γ Ω x y).card ≤ p ^ S.card := by
    let A_slice := (congrSlice p n γ Ω x y).image fun x' ↦ (x', y)
    have hA_sub : A_slice ⊆ Ω := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x', hx', rfl⟩
      exact (mem_congrSlice_iff.mp hx').1
    have hA_card : A_slice.card = (congrSlice p n γ Ω x y).card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
    have hA_img : A_slice.image (tiltMap p n γ α) ⊆
        tiltedSet p n γ α Ω ∩ ZMod.plane p (n - γ) (tiltMap p n γ α (x, y)) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨z, hzA, rfl⟩
      rcases Finset.mem_image.mp hzA with ⟨x', hx', rfl⟩
      rcases mem_congrSlice_iff.mp hx' with ⟨hx'Ω, hx'_mod⟩
      refine Finset.mem_inter.mpr ⟨mem_tiltedSet_iff.mpr ⟨x', y, hx'Ω, rfl⟩, ?_⟩
      have hx'_plane : x' ∈ ZMod.plane p (n - γ) x := by
        rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq (pow_dvd_pow p (Nat.sub_le n γ))]
        exact hx'_mod
      rcases ZMod.mem_plane_iff.mp hx'_plane with ⟨w, hw⟩
      refine ZMod.mem_plane_iff.mpr ⟨w, ?_⟩
      simp only [tiltMap_apply]
      rw [hw]
      ring
    have hcard_inter :
        (tiltedSet p n γ α Ω ∩ ZMod.plane p (n - γ) (tiltMap p n γ α (x, y))).card =
          p ^ S.card := by
      have hlev : ((tiltMap p n γ α (x, y)).val : ZMod (p ^ (n - γ))) ∈
          levelModSet p n (tiltedSet p n γ α Ω) (n - γ) :=
        mem_levelModSet_iff.mpr
          ⟨tiltMap p n γ α (x, y), mem_tiltedSet_iff.mpr ⟨x, y, hxy, rfl⟩, rfl⟩
      rw [htilt_hom.card_inter_plane hp (Nat.sub_le n γ) hlev]
      congr 1
      have hfilt_eq :
          ((insert γ I).image (fun i ↦ n - 1 - i)).filter (n - γ ≤ ·) =
            S.image fun i ↦ n - 1 - i := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert, S]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hle⟩
          rcases hi with rfl | hiI
          · omega
          · have hi_lt : i < n := (mem_prodBranchSet_iff.mp hiI).1
            exact ⟨i, ⟨hiI, by omega⟩, rfl⟩
        · rintro ⟨i, ⟨hiI, hiγ⟩, rfl⟩
          exact ⟨⟨i, Or.inr hiI, rfl⟩, by omega⟩
      rw [hfilt_eq, Finset.card_image_of_injOn]
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < n := Finset.mem_range.mp (hS_sub hi₁)
      have h2 : i₂ < n := Finset.mem_range.mp (hS_sub hi₂)
      dsimp only at heq
      omega
    calc (congrSlice p n γ Ω x y).card
        = A_slice.card := hA_card.symm
      _ = (A_slice.image (tiltMap p n γ α)).card :=
          (Finset.card_image_of_injOn (htilt_inj.mono hA_sub)).symm
      _ ≤ (tiltedSet p n γ α Ω ∩ ZMod.plane p (n - γ) (tiltMap p n γ α (x, y))).card :=
          Finset.card_le_card hA_img
      _ = p ^ S.card := hcard_inter
  have hslice_eq : congrSlice p n γ Ω x y = prodSlice Ω y ∩ ZMod.plane p (n - γ) x := by
    ext x'
    simp only [mem_congrSlice_iff, Finset.mem_inter, mem_prodSlice_iff, ZMod.plane_def,
      ZMod.mem_grid_iff_mod_eq (pow_dvd_pow p (Nat.sub_le n γ))]
  have hplane_sub : ∀ {β : ℕ} (z : ZMod (p ^ n)), n - γ ≤ β → β ≤ n →
      z.val % p ^ (n - γ) = x.val % p ^ (n - γ) →
      ZMod.plane p β z ⊆ ZMod.plane p (n - γ) x := by
    intro β z hγβ _ hzx a ha
    rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq (pow_dvd_pow p (Nat.sub_le n γ))]
    rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq (pow_dvd_pow p ‹β ≤ n›)] at ha
    have hdiv : p ^ (n - γ) ∣ p ^ β := pow_dvd_pow p hγβ
    calc a.val % p ^ (n - γ)
        = (a.val % p ^ β) % p ^ (n - γ) := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = (z.val % p ^ β) % p ^ (n - γ) := by rw [ha]
      _ = z.val % p ^ (n - γ) := Nat.mod_mod_of_dvd _ hdiv
      _ = x.val % p ^ (n - γ) := hzx
  have hplane_disj : ∀ {β : ℕ} (z : ZMod (p ^ n)), n - γ ≤ β → β ≤ n →
      z.val % p ^ (n - γ) ≠ x.val % p ^ (n - γ) →
      Disjoint (ZMod.plane p (n - γ) x) (ZMod.plane p β z) := by
    intro β z hγβ hβn hzx
    rw [Finset.disjoint_left]
    intro a hax haz
    rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq (pow_dvd_pow p (Nat.sub_le n γ))] at hax
    rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq (pow_dvd_pow p hβn)] at haz
    have hdiv : p ^ (n - γ) ∣ p ^ β := pow_dvd_pow p hγβ
    apply hzx
    calc z.val % p ^ (n - γ)
        = (z.val % p ^ β) % p ^ (n - γ) := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = (a.val % p ^ β) % p ^ (n - γ) := by rw [← haz]
      _ = a.val % p ^ (n - γ) := Nat.mod_mod_of_dvd _ hdiv
      _ = x.val % p ^ (n - γ) := hax
  have hzero : ∀ i ∈ S,
      ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (congrSlice p n γ Ω x y) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hiγ⟩
    have hi_lt : i < n := (mem_prodBranchSet_iff.mp hiI).1
    have hmem_y : ((p ^ i : ℕ) : ZMod (p ^ n)) ∈ zmodZeroSet (prodSlice Ω y) :=
      zmodZeroSet_prodSlice_of_forall (fun b ↦
        mem_prodZeroSet_of_lt_gammaOmega hp hn hTil hcard ht1 htn hI hiI hiγ b) y
    have hcyc_y : Polynomial.cyclotomic (p ^ (n - i)) ℤ ∣ ZMod.setMaskPoly (prodSlice Ω y) :=
      (mem_zmodZeroSet_pow_iff_cyclotomic_dvd hp hi_lt (prodSlice Ω y)).mp hmem_y
    have hplane_y := (ZMod.cyclotomic_prime_pow_dvd_setMaskPoly_iff (α := n - i) hp
      (by omega) (pow_dvd_pow p (Nat.sub_le n i)) (prodSlice Ω y)).mp hcyc_y
    rw [mem_zmodZeroSet_pow_iff_cyclotomic_dvd hp hi_lt,
      ZMod.cyclotomic_prime_pow_dvd_setMaskPoly_iff (α := n - i) hp (by omega)
        (pow_dvd_pow p (Nat.sub_le n i))]
    intro z
    rw [hslice_eq]
    by_cases hzx : z.val % p ^ (n - γ) = x.val % p ^ (n - γ)
    · have hinter1 : (prodSlice Ω y ∩ ZMod.plane p (n - γ) x) ∩ ZMod.plane p (n - i) z =
          prodSlice Ω y ∩ ZMod.plane p (n - i) z := by
        rw [Finset.inter_assoc,
          Finset.inter_eq_right.mpr (hplane_sub z (by omega) (Nat.sub_le n i) hzx)]
      have hinter2 : (prodSlice Ω y ∩ ZMod.plane p (n - γ) x) ∩ ZMod.plane p (n - i - 1) z =
          prodSlice Ω y ∩ ZMod.plane p (n - i - 1) z := by
        rw [Finset.inter_assoc,
          Finset.inter_eq_right.mpr (hplane_sub z (by omega) (by omega) hzx)]
      rw [hinter1, hinter2]
      exact hplane_y z
    · have hemp1 : (prodSlice Ω y ∩ ZMod.plane p (n - γ) x) ∩ ZMod.plane p (n - i) z = ∅ := by
        rw [Finset.inter_assoc, Finset.disjoint_iff_inter_eq_empty.mp
          (hplane_disj z (by omega) (Nat.sub_le n i) hzx), Finset.inter_empty]
      have hemp2 :
          (prodSlice Ω y ∩ ZMod.plane p (n - γ) x) ∩ ZMod.plane p (n - i - 1) z = ∅ := by
        rw [Finset.inter_assoc, Finset.disjoint_iff_inter_eq_empty.mp
          (hplane_disj z (by omega) (by omega) hzx), Finset.inter_empty]
      rw [hemp1, hemp2, Finset.card_empty, mul_zero]
  have hne : (congrSlice p n γ Ω x y).Nonempty := ⟨x, mem_congrSlice_iff.mpr ⟨hxy, rfl⟩⟩
  exact isPHomogeneousWith_of_branchSet_card_eq hp hne hcard_le hS_sub rfl hzero

/-- Under the hypotheses of `main2`(3), `gammaOmega p n Ω < n`, `gammaOmega p n Ω` belongs to
`Finset.range n \ prodBranchSet p n p Ω`, admits some `b₀ ≠ 0` with `(p ^ gammaOmega p n Ω, b₀) ∈
prodZeroSet Ω`, and is the minimal index in `Finset.range n \ prodBranchSet p n p Ω` with this
property. -/
theorem gammaOmega_isMin_offBranch {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1)
    (hex : ∃ j ∈ Finset.range n \ prodBranchSet p n p Ω,
      ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) :
    gammaOmega p n Ω < n ∧
      gammaOmega p n Ω ∈ Finset.range n \ prodBranchSet p n p Ω ∧
      (∃ b₀ : ZMod p, b₀ ≠ 0 ∧
        (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω) ∧
      (∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        (∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) →
          gammaOmega p n Ω ≤ j) := by
  rcases hex with ⟨j, hj, b, hb, hj_mem⟩
  rcases Finset.mem_sdiff.mp hj with ⟨hj_range, hj_notI⟩
  have hj_lt : j < n := Finset.mem_range.mp hj_range
  have hgam_le_j : gammaOmega p n Ω ≤ j :=
    gammaOmega_le (mem_gammaCandidates_iff.mpr ⟨hj_lt.le, hj_notI, b, hb, hj_mem⟩)
  have hgam_lt : gammaOmega p n Ω < n := hgam_le_j.trans_lt hj_lt
  have hcand :=
    mem_gammaCandidates_iff.mp (gammaOmega_mem_gammaCandidates hp hn hTil hcard ht1 htn hI)
  refine ⟨hgam_lt, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hgam_lt, hcand.2.1⟩, hcand.2.2, ?_⟩
  intro k hk ⟨bk, hbk, hk_mem⟩
  rcases Finset.mem_sdiff.mp hk with ⟨hk_range, hk_notI⟩
  exact gammaOmega_le
    (mem_gammaCandidates_iff.mpr ⟨(Finset.mem_range.mp hk_range).le, hk_notI, bk, hbk, hk_mem⟩)

/-- Uniqueness of the minimal off-branch index: any `j₀ ∈ Finset.range n \ prodBranchSet p n p Ω`
minimal for `(∃ b ≠ 0, (p ^ j₀, b) ∈ prodZeroSet Ω)` equals `gammaOmega p n Ω`. -/
theorem eq_gammaOmega_of_isMin_offBranch {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1) {j₀ : ℕ}
    (hj₀ : j₀ ∈ Finset.range n \ prodBranchSet p n p Ω)
    (hb₀ : ∃ b₀ : ZMod p, b₀ ≠ 0 ∧ (((p ^ j₀ : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω)
    (hmin : ∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
      (∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) → j₀ ≤ j) :
    j₀ = gammaOmega p n Ω := by
  obtain ⟨_, hgam_mem, hgam_b, hgam_min⟩ :=
    gammaOmega_isMin_offBranch hp hn hTil hcard ht1 htn hI ⟨j₀, hj₀, hb₀⟩
  exact le_antisymm (hmin _ hgam_mem hgam_b) (hgam_min j₀ hj₀ hb₀)

/-- Part (1) of Theorem `\label{main2}` (generalized without assuming a tiling complement or
bounds `1 ≤ n`, `1 ≤ t ≤ n`): if `|(prodBranchSet p n p Ω)| = t` and `Ω.card = p ^ t`, then
`Ω.image Prod.fst` has cardinality `p ^ t` and is `p`-homogeneous with branched level set
`(prodBranchSet p n p Ω).image fun i ↦ n - 1 - i`. -/
theorem main2_part1 {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) {Ω : Finset (ZMod (p ^ n) × ZMod p)}
    (hcard : Ω.card = p ^ t) (hI : (prodBranchSet p n p Ω).card = t) :
    (Ω.image Prod.fst).card = p ^ t ∧
      IsPHomogeneousWith p n (Ω.image Prod.fst)
        ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i) :=
  isPHomogeneousWith_image_fst_of_card_prodBranchSet_eq hp hcard hI

/-- Repaired Part (2) of Theorem `\label{main2}`: if `|(prodBranchSet p n p Ω)| = t - 1` and
`((p ^ j : ℕ), b) ∉ prodZeroSet Ω` for all `j ∈ Finset.range n \ prodBranchSet p n p Ω` and
`b ≠ 0`, then every horizontal slice `prodSlice Ω b` has cardinality `p ^ (t - 1)` and is
`p`-homogeneous with the common branched level set
`(prodBranchSet p n p Ω).image fun i ↦ n - 1 - i`. -/
theorem main2_part2 {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1)
    (hnot : ∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
      ∀ b : ZMod p, b ≠ 0 → (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω) :
    ∀ b : ZMod p, (prodSlice Ω b).card = p ^ (t - 1) ∧
      IsPHomogeneousWith p n (prodSlice Ω b)
        ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i) := by
  have hcand := gammaOmega_mem_gammaCandidates hp hn hTil hcard ht1 htn hI
  have hgam_le : gammaOmega p n Ω ≤ n := (mem_gammaCandidates_iff.mp hcand).1
  have hgam_ge : n ≤ gammaOmega p n Ω := by
    by_contra hlt
    rcases (mem_gammaCandidates_iff.mp hcand).2 with ⟨hnotI, b, hb, hmem⟩
    exact hnot (gammaOmega p n Ω) (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (not_le.mp hlt),
      hnotI⟩) b hb hmem
  exact isPHomogeneousWith_prodSlice_of_gammaOmega_eq hp hn hTil hcard ht1 htn hI
    (le_antisymm hgam_le hgam_ge)

/-- Repaired Part (3) of Theorem `\label{main2}`: if `|(prodBranchSet p n p Ω)| = t - 1` and
some `(p ^ j, b)` with `j ∈ Finset.range n \ prodBranchSet p n p Ω` and `b ≠ 0` lies in
`prodZeroSet Ω`, then the minimal such index `j₀ = gammaOmega p n Ω` satisfies `j₀ < n`,
`tiltedSet p n j₀ b₀ Ω` has cardinality `p ^ t` and is `p`-homogeneous with branched level set
`(insert j₀ (prodBranchSet p n p Ω)).image fun i ↦ n - 1 - i` for every `b₀` with
`(p ^ j₀, b₀) ∈ prodZeroSet Ω`, and every congruent slice `congrSlice p n j₀ Ω x y` modulo
`p ^ (n - j₀)` is `p`-homogeneous with the common branched level set
`((prodBranchSet p n p Ω).filter (· < j₀)).image fun i ↦ n - 1 - i`. -/
theorem main2_part3 {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hI : (prodBranchSet p n p Ω).card = t - 1)
    (hex : ∃ j ∈ Finset.range n \ prodBranchSet p n p Ω,
      ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) :
    gammaOmega p n Ω < n ∧
      gammaOmega p n Ω ∈ Finset.range n \ prodBranchSet p n p Ω ∧
      (∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        (∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) →
          gammaOmega p n Ω ≤ j) ∧
      (∃ b₀ : ZMod p, b₀ ≠ 0 ∧
        (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω) ∧
      (∀ b₀ : ZMod p, (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω →
        (tiltedSet p n (gammaOmega p n Ω) b₀ Ω).card = p ^ t ∧
          IsPHomogeneousWith p n (tiltedSet p n (gammaOmega p n Ω) b₀ Ω)
            ((insert (gammaOmega p n Ω) (prodBranchSet p n p Ω)).image fun i ↦ n - 1 - i)) ∧
      (∀ x y, (x, y) ∈ Ω →
        (congrSlice p n (gammaOmega p n Ω) Ω x y).card =
          p ^ ((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).card ∧
          IsPHomogeneousWith p n (congrSlice p n (gammaOmega p n Ω) Ω x y)
            (((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).image fun i ↦ n - 1 - i)) := by
  obtain ⟨hgam_lt, hgam_mem, hgam_b, hgam_min⟩ :=
    gammaOmega_isMin_offBranch hp hn hTil hcard ht1 htn hI hex
  refine ⟨hgam_lt, hgam_mem, hgam_min, hgam_b, fun b₀ hb₀ ↦ ?_,
    isPHomogeneousWith_congrSlice_of_gammaOmega_lt hp hn hTil hcard ht1 htn hI hgam_lt⟩
  obtain ⟨hcard_tilt, _, hhom_tilt⟩ :=
    isPHomogeneousWith_tiltedSet_of_gammaOmega_lt hp hn hTil hcard ht1 htn hI hgam_lt hb₀
  exact ⟨hcard_tilt, hhom_tilt⟩

/-- Repaired Theorem `\label{main2}` combining Parts (1), (2), and (3) for every tiling pair
`(Ω, T)` in `ZMod (p ^ n) × ZMod p` with `Ω.card = p ^ t` (`1 ≤ t ≤ n`). -/
theorem main2 {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ((prodBranchSet p n p Ω).card = t →
      (Ω.image Prod.fst).card = p ^ t ∧
        IsPHomogeneousWith p n (Ω.image Prod.fst)
          ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i)) ∧
    ((prodBranchSet p n p Ω).card = t - 1 →
      (∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        ∀ b : ZMod p, b ≠ 0 → (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω) →
      ∀ b : ZMod p, (prodSlice Ω b).card = p ^ (t - 1) ∧
        IsPHomogeneousWith p n (prodSlice Ω b)
          ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i)) ∧
    ((prodBranchSet p n p Ω).card = t - 1 →
      (∃ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) →
      gammaOmega p n Ω < n ∧
        gammaOmega p n Ω ∈ Finset.range n \ prodBranchSet p n p Ω ∧
        (∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
          (∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) →
            gammaOmega p n Ω ≤ j) ∧
        (∃ b₀ : ZMod p, b₀ ≠ 0 ∧
          (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω) ∧
        (∀ b₀ : ZMod p, (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω →
          (tiltedSet p n (gammaOmega p n Ω) b₀ Ω).card = p ^ t ∧
            IsPHomogeneousWith p n (tiltedSet p n (gammaOmega p n Ω) b₀ Ω)
              ((insert (gammaOmega p n Ω) (prodBranchSet p n p Ω)).image fun i ↦ n - 1 - i)) ∧
        (∀ x y, (x, y) ∈ Ω →
          (congrSlice p n (gammaOmega p n Ω) Ω x y).card =
            p ^ ((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).card ∧
            IsPHomogeneousWith p n (congrSlice p n (gammaOmega p n Ω) Ω x y)
              (((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).image
                fun i ↦ n - 1 - i))) :=
  ⟨fun hI ↦ main2_part1 hp hcard hI,
   fun hI hnot ↦ main2_part2 hp hn hTil hcard ht1 htn hI hnot,
   fun hI hex ↦ main2_part3 hp hn hTil hcard ht1 htn hI hex⟩

/-- Exhaustive three-case classification corresponding to Theorem `\label{main2}`: every tiling
pair `(Ω, T)` in `ZMod (p ^ n) × ZMod p` with `Ω.card = p ^ t` (`1 ≤ t ≤ n`) satisfies exactly
one of the three cases in `main2`. -/
theorem main2_trichotomy {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ((prodBranchSet p n p Ω).card = t ∧
      (Ω.image Prod.fst).card = p ^ t ∧
        IsPHomogeneousWith p n (Ω.image Prod.fst)
          ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i)) ∨
    ((prodBranchSet p n p Ω).card = t - 1 ∧
      (∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        ∀ b : ZMod p, b ≠ 0 → (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω) ∧
      (∀ b : ZMod p, (prodSlice Ω b).card = p ^ (t - 1) ∧
        IsPHomogeneousWith p n (prodSlice Ω b)
          ((prodBranchSet p n p Ω).image fun i ↦ n - 1 - i))) ∨
    ((prodBranchSet p n p Ω).card = t - 1 ∧
      (∃ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) ∧
      (gammaOmega p n Ω < n ∧
        gammaOmega p n Ω ∈ Finset.range n \ prodBranchSet p n p Ω ∧
        (∀ j ∈ Finset.range n \ prodBranchSet p n p Ω,
          (∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω) →
            gammaOmega p n Ω ≤ j) ∧
        (∃ b₀ : ZMod p, b₀ ≠ 0 ∧
          (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω) ∧
        (∀ b₀ : ZMod p, (((p ^ gammaOmega p n Ω : ℕ) : ZMod (p ^ n)), b₀) ∈ prodZeroSet Ω →
          (tiltedSet p n (gammaOmega p n Ω) b₀ Ω).card = p ^ t ∧
            IsPHomogeneousWith p n (tiltedSet p n (gammaOmega p n Ω) b₀ Ω)
              ((insert (gammaOmega p n Ω) (prodBranchSet p n p Ω)).image fun i ↦ n - 1 - i)) ∧
        (∀ x y, (x, y) ∈ Ω →
          (congrSlice p n (gammaOmega p n Ω) Ω x y).card =
            p ^ ((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).card ∧
            IsPHomogeneousWith p n (congrSlice p n (gammaOmega p n Ω) Ω x y)
              (((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).image
                fun i ↦ n - 1 - i)))) := by
  rcases card_prodBranchSet_eq_sub_one_or_self hp hn hTil hcard ht1 htn with hI | hI
  · by_cases hex : ∃ j ∈ Finset.range n \ prodBranchSet p n p Ω,
        ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω
    · exact Or.inr (Or.inr ⟨hI, hex, main2_part3 hp hn hTil hcard ht1 htn hI hex⟩)
    · push Not at hex
      exact Or.inr (Or.inl ⟨hI, hex, main2_part2 hp hn hTil hcard ht1 htn hI hex⟩)
  · exact Or.inl ⟨hI, main2_part1 hp hcard hI⟩

end ZpnZpStructure

end Papers.arxiv_2411_02696
