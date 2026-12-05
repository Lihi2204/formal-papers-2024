module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.NarrowSenseBCH
public import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# Section 4 (Part 2b): Reed–Solomon Codes, Bivariate Prop 4.7, Corollary 4.8, `IsMDS`, & Ex. 4.9

This module formalizes the Singleton bound, bivariate Proposition 4.7, Reed–Solomon MDS and
multiplied-dimension results, canonical `TauCeti.grsCode` / `TauCeti.reedSolomonCode` /
`TauCeti.IsMDS` bridges, and Example 4.9 from Section 4 of José Joaquín Bernal, Diana H.
Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying dimension of
cyclic codes"* (`arXiv:2402.04295v1`):

1. **Singleton bound and bivariate Proposition 4.7**:
   `minDist1D_le_sub_finrank_add_one` (from `TauCeti.finrank_add_hammingMinDist_le_card_add_one`)
   and `bchCode2D_singleton_one_of_eq_sub_one`.
2. **1D and multiplied Reed–Solomon codes (Corollary 4.8)**:
   `reedSolomon1D_finrank_and_minDist`, `multiplied_reedSolomon_finrank_and_minDist`, exact
   identifications `toFinLinearCode1D_bchCode1D_eq_grsCode` (`TauCeti.grsCode`) and
   `toFinLinearCode1D_bchCode1D_one_eq_reedSolomonCode` (`TauCeti.reedSolomonCode`), MDS property
   `isMDS_toLinearCode1D_reedSolomon`, and non-MDS proof
   `not_isMDS_toLinearCode2D_multiplied_reedSolomon`.
3. **Example 4.9**: `example_4_9_reedSolomon_255_223` and `exists_example_4_9_witness` over
   $\mathbb{F}_{2^8}$ (`GaloisField 2 8`).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Proposition 4.7 (`\label{multiplicar dimension una cara}`, lines 288–298).
  * Corollary 4.8 & non-MDS remark (lines 300–308).
  * Example 4.9 (lines 310–314): $RS(255, 223)$ multiplied by $n = 5$ over $\mathbb{F}_{2^8}$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2402_04295

/-! ### Singleton bound, bivariate Prop 4.7, Corollary 4.8, `TauCeti.grsCode`/`IsMDS`, Ex. 4.9 -/

section ReedSolomonAndProposition47

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n r r₁ r₂ : ℕ}

private theorem coprime_of_eq_sub_one [NeZero r] {q : ℕ} (hr : r = q - 1) : Nat.Coprime r q := by
  have hr_pos : 0 < r := NeZero.pos r
  have hq_eq : q = r + 1 := by omega
  rw [hq_eq]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)

/-- **1D Singleton Bound**: for any nonzero cyclic code $C$ in $F(r)$,
$d(C) \le r - \dim_F(C) + 1$, derived from `TauCeti.finrank_add_hammingMinDist_le_card_add_one`. -/
theorem minDist1D_le_sub_finrank_add_one [NeZero r] {C : CyclicIdealCode F r} (hC : C ≠ ⊥) :
    minDist1D C ≤ r - Module.finrank F C + 1 := by
  classical
  have hle :=
    TauCeti.finrank_add_hammingMinDist_le_card_add_one (mt toLinearCode1D_eq_bot_iff.mp hC)
  rw [finrank_toLinearCode1D, ZMod.card, ← minDist1D_def] at hle; omega

/-- When $r = q - 1$, $q \equiv 1 \pmod r$, so every 1D $q$-orbit in $\mathbb{Z}_r$ is a
singleton. -/
theorem qOrbit1D_eq_singleton_of_eq_sub_one [NeZero r] {q : ℕ} (hr : r = q - 1) (a : ZMod r) :
    qOrbit1D q a = {a} := by
  have hq1 : (q : ZMod r) = 1 := by
    have hr_pos : 0 < r := NeZero.pos r
    rw [show q = r + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  ext x; rw [mem_qOrbit1D_iff, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, hq1, one_pow, mul_one], fun h ↦ ⟨0, by simp [h]⟩⟩

/-- When $r = q - 1$, $\mathrm{bchDefiningSet1D}\ q\ r\ b\ \delta =
\mathrm{bchConsecSet1D}\ r\ b\ \delta$. -/
theorem bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one [NeZero r] {q : ℕ} (hr : r = q - 1)
    (b δ : ℕ) : bchDefiningSet1D q r b δ = bchConsecSet1D r b δ := by
  ext a; simp [bchDefiningSet1D_def, qOrbit1D_eq_singleton_of_eq_sub_one hr]

@[simp] theorem card_bchConsecSet1D (b : ℕ) {δ : ℕ} (hδ : δ ≤ r + 1) :
    (bchConsecSet1D r b δ).card = δ - 1 := by
  rw [bchConsecSet1D_def, Finset.card_image_of_injOn, Finset.card_range]
  intro l₁ hl₁ l₂ hl₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂
  have hadd : (b : ZMod r) + (l₁ : ZMod r) = (b : ZMod r) + (l₂ : ZMod r) := by
    simpa [Nat.cast_add] using heq
  have hval := congr_arg ZMod.val (add_left_cancel hadd)
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval

/-- For $1 \le \delta \le r$, $sd^*(M(\mathrm{bchConsecSet1D}\ r\ b\ \delta)) = \delta$. -/
theorem strongApparentDistVec_bchConsecSet1D [NeZero r] (b : ℕ) {δ : ℕ}
    (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    strongApparentDistVec (affordedVector1D ℕ (bchConsecSet1D r b δ)) = δ := by
  set D := bchConsecSet1D r b δ
  have hD_card : D.card = δ - 1 := card_bchConsecSet1D b (by omega)
  have hne : D ≠ Finset.univ := fun huniv ↦ by
    have := congr_arg Finset.card huniv; rw [hD_card, Finset.card_univ, ZMod.card] at this; omega
  have hv := affordedVector1D_ne_zero_of_ne_univ ℕ hne
  rw [strongApparentDistVec_of_ne_zero hv]
  refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) ?_
  · have hsub : consecZeroIndices1D (affordedVector1D ℕ D) a ⊆ D := fun x hx ↦ by
      rw [consecZeroIndices1D_def] at hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have h0 := apply_add_eq_zero_of_lt_consecZeroLen1D (Finset.mem_range.mp hj)
      rw [affordedVector1D_apply] at h0; by_contra hnot; simp [hnot] at h0
    have hle := Finset.card_le_card hsub; rw [card_consecZeroIndices1D, hD_card] at hle; omega
  · have hlen : δ - 1 ≤ consecZeroLen1D (affordedVector1D ℕ D) (b : ZMod r) :=
      le_consecZeroLen1D_of_forall_lt hv fun l hl ↦ by
        have hmem : (b : ZMod r) + (l : ZMod r) ∈ D := by
          dsimp only [D]; rw [bchConsecSet1D_def]
          exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, by push_cast; rfl⟩
        simp [affordedVector1D_apply, hmem]
    have hsup := Finset.le_sup (f := fun a : ZMod r ↦
      consecZeroLen1D (affordedVector1D ℕ D) a + 1) (Finset.mem_univ (b : ZMod r))
    omega

variable [Fintype F]

/-- **Proposition 4.7 (bivariate case $k = 2$)**: for $B_q(\hat\alpha, \{2\}, \{\delta\}, \{b\})$
in $\mathbb{F}_q(r_1, r_2)$ with $r_2 = q - 1$ and $1 \le \delta \le r_2$,
$\mathcal{D}_{\hat\alpha}(B_q(\hat\alpha, \{2\}, \{\delta\}, \{b\})) =
\mathbb{Z}_{r_1} \times \mathrm{bchConsecSet1D}\ r_2\ b\ \delta$,
$sd_{\hat\alpha}^*(B_q(\hat\alpha, \{2\}, \{\delta\}, \{b\})) = \delta$, and
$\dim_{\mathbb{F}_q} B_q(\hat\alpha, \{2\}, \{\delta\}, \{b\}) = (r_2 - \delta + 1) r_1$. -/
theorem bchCode2D_singleton_one_of_eq_sub_one [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hr₂ : r₂ = Fintype.card F - 1)
    (b : ℕ) {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r₂) :
    definingSet2D αp (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b)) =
        multipliedDefiningSet r₁ (bchConsecSet1D r₂ b δ) ∧
      strongApparentDistCodeAt2D αp (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b)) = δ ∧
      Module.finrank F (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b)) =
        (r₂ - δ + 1) * r₁ := by
  set q := Fintype.card F
  have hcop₂ : Nat.Coprime r₂ q := coprime_of_eq_sub_one hr₂
  have hdef : definingSet2D αp (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b)) =
      multipliedDefiningSet r₁ (bchConsecSet1D r₂ b δ) := by
    rw [bchCode2D_def, definingSet2D_codeOfDefiningSet2D hα hcop₁ hcop₂
      (isQOrbitClosed2D_bchDefiningSet2D q {1} _ _),
      bchDefiningSet2D_singleton_one_eq_multipliedDefiningSet hcop₁,
      bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one hr₂]
  have hD1_closed : IsQOrbitClosed1D q (bchConsecSet1D r₂ b δ) :=
    bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one hr₂ b δ ▸
      isQOrbitClosed1D_bchDefiningSet1D q b δ
  have hD1_card : (bchConsecSet1D r₂ b δ).card = δ - 1 := card_bchConsecSet1D b (by omega)
  have hD1_ne : bchConsecSet1D r₂ b δ ≠ Finset.univ := fun huniv ↦ by
    have := congr_arg Finset.card huniv; rw [hD1_card, Finset.card_univ, ZMod.card] at this; omega
  have hsd : strongApparentDistCodeAt2D αp
      (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b)) = δ := by
    rw [strongApparentDistCodeAt2D_eq_minStrongApparentDist hα hcop₁ hcop₂, hdef,
      minStrongApparentDistMatrix2D_multipliedDefiningSet hD1_closed hD1_ne,
      strongApparentDistVec_bchConsecSet1D b hδ_pos hδ_le]
  have hdim : Module.finrank F (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b)) =
      (r₂ - δ + 1) * r₁ := by
    have hfin := (finrank_abelianCode hα hcop₁ hcop₂
      (bchCode2D F r₁ r₂ αp {1} (fun _ ↦ δ) (fun _ ↦ b))).2.1
    rw [hfin, hdef, card_multipliedDefiningSet, hD1_card, ← Nat.mul_sub_left_distrib, mul_comm]
    congr 1; omega
  exact ⟨hdef, hsd, hdim⟩

/-- For a 1D Reed–Solomon code $R = B_q(\alpha, \delta, b)$ of length $r = q - 1$
($1 \le \delta \le r$), $\dim_{\mathbb{F}_q}(R) = r - \delta + 1$ and
$d(R) = sd^*(R) = sd_\alpha^*(R) = \delta$. -/
theorem reedSolomon1D_finrank_and_minDist [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hr : r = Fintype.card F - 1)
    (b : ℕ) {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    let R := bchCode1D F r α b δ
    Module.finrank F R = r - δ + 1 ∧ minDist1D R = δ ∧
      strongApparentDistCode1D L R = δ ∧ strongApparentDistCodeAt1D α R = δ ∧
      α ∈ optimizedRoots1D L R := by
  set q := Fintype.card F
  have hcop : Nat.Coprime r q := coprime_of_eq_sub_one hr
  have hdef : definingSet1D α (bchCode1D F r α b δ) = bchConsecSet1D r b δ := by
    rw [bchCode1D_def,
      definingSet1D_codeOfDefiningSet1D hα hcop (isQOrbitClosed1D_bchDefiningSet1D q b δ),
      bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one hr]
  have hcard : (bchConsecSet1D r b δ).card = δ - 1 := card_bchConsecSet1D b (by omega)
  have hdim : Module.finrank F (bchCode1D F r α b δ) = r - δ + 1 := by
    rw [(finrank_cyclicIdealCode hα hcop (bchCode1D F r α b δ)).2.1, hdef, hcard]; omega
  have hR_ne : bchCode1D F r α b δ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Module.finrank_zero_of_subsingleton] at hdim; omega
  have hD_ne : bchDefiningSet1D q r b δ ≠ Finset.univ := by
    rw [bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one hr]; intro huniv
    have := congr_arg Finset.card huniv; rw [hcard, Finset.card_univ, ZMod.card] at this; omega
  obtain ⟨hbch_at, hbch_sup, hbch_min⟩ := le_strongApparentDistCode1D_bchCode1D hα hcop hD_ne
  have hsing := minDist1D_le_sub_finrank_add_one hR_ne; rw [hdim] at hsing
  have h_at_le := strongApparentDistCodeAt1D_le_strongApparentDistCode1D (L := L)
    (C := bchCode1D F r α b δ) hα
  have h_sup_le := strongApparentDistCode1D_le_minDist1D (L := L) hcop (bchCode1D F r α b δ)
  exact ⟨hdim, by omega, by omega, by omega, mem_optimizedRoots1D_iff.mpr ⟨hα, by omega⟩⟩

/-- **Canonical GRS bridge for 1D Reed–Solomon BCH codes**: for $r = |F| - 1$ and a primitive
$r$-th root of unity $\alpha \in F$, `toFinLinearCode1D (bchCode1D F r α b δ)` equals the
canonical Generalized Reed–Solomon evaluation code `TauCeti.grsCode` at points `fun j ↦ α ^ j`
and column weights `fun j ↦ α ^ ((1 - b) * j)`. -/
theorem toFinLinearCode1D_bchCode1D_eq_grsCode [NeZero r] {α : F}
    (hα : IsPrimitiveRoot α r) (hr : r = Fintype.card F - 1)
    (b : ℕ) {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    toFinLinearCode1D (bchCode1D F r α b δ) =
      TauCeti.grsCode (fun j : Fin r ↦ α ^ (j : ℕ))
        (fun j : Fin r ↦ Units.mk0
          (zmodPow α ((1 - (b : ZMod r)) * ((j : ℕ) : ZMod r)))
          (zmodPow_ne_zero hα.pow_eq_one _))
        (r - δ + 1) := by
  set pts : Fin r → F := fun j ↦ α ^ (j : ℕ)
  set w : Fin r → Fˣ := fun j ↦ Units.mk0
    (zmodPow α ((1 - (b : ZMod r)) * ((j : ℕ) : ZMod r)))
    (zmodPow_ne_zero hα.pow_eq_one _)
  have hpts_val (j : Fin r) : pts j = zmodPow α ((j : ℕ) : ZMod r) := by
    rw [zmodPow_def, ZMod.val_natCast_of_lt j.isLt]
  have hpts_inj : Function.Injective pts := fun i j hij ↦ by
    have hz := zmodPow_injective hα ((hpts_val i).symm.trans (hij.trans (hpts_val j)))
    rw [← ZMod.finEquiv_apply, ← ZMod.finEquiv_apply] at hz
    exact (ZMod.finEquiv r).injective hz
  have hk : r - δ + 1 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; omega
  have hle : TauCeti.grsCode pts w (r - δ + 1) ≤ toFinLinearCode1D (bchCode1D F r α b δ) := by
    intro v hv
    rw [TauCeti.mem_grsCode] at hv
    rcases hv with ⟨f, hf_deg, hfv⟩
    rw [mem_toFinLinearCode1D_iff, bchCode1D_def,
      bchDefiningSet1D_eq_bchConsecSet1D_of_eq_sub_one hr,
      mem_codeOfDefiningSet1D_iff hα.pow_eq_one]
    intro a ha
    by_cases hf0 : f = 0
    · have hof0 : ofCoeffVec1D (fun z : ZMod r ↦ v ((ZMod.finEquiv r).symm z)) = 0 := by
        ext z; simp [← hfv, hf0]
      rw [hof0, evalAtRoot1D_zero]
    · have hnat : f.natDegree < r - δ + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf_deg)
      rw [bchConsecSet1D_def, Finset.mem_image] at ha
      rcases ha with ⟨l, hl, rfl⟩
      rw [Finset.mem_range] at hl
      rw [evalAtRoot1D_def]
      rw [Fintype.sum_equiv (ZMod.finEquiv r).symm.toEquiv _ (fun j : Fin r ↦
          v j * zmodPow α (((j : ℕ) : ZMod r) * ((b + l : ℕ) : ZMod r))) (fun z ↦ by
        have heqv : (ZMod.finEquiv r).symm.toEquiv z = (ZMod.finEquiv r).symm z := rfl
        rw [heqv, coeff_ofCoeffVec1D, Algebra.algebraMap_self, RingHom.id_apply]
        congr 2
        rw [← ZMod.finEquiv_apply, RingEquiv.apply_symm_apply])]
      have hterm : ∀ j : Fin r,
          v j * zmodPow α (((j : ℕ) : ZMod r) * ((b + l : ℕ) : ZMod r)) =
            ∑ t ∈ Finset.range (r - δ + 1),
              f.coeff t * zmodPow α (((1 + t + l : ℕ) : ZMod r) * ((j : ℕ) : ZMod r)) := by
        intro j
        rw [← hfv j, Polynomial.eval_eq_sum_range' (x := pts j) hnat, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hwj : (w j : F) = zmodPow α ((1 - (b : ZMod r)) * ((j : ℕ) : ZMod r)) := rfl
        have hptj : (pts j) ^ t = zmodPow α (((j : ℕ) : ZMod r) * (t : ZMod r)) := by
          rw [hpts_val j, zmodPow_pow_nat hα.pow_eq_one]
        have hzpow :
            zmodPow α ((1 - (b : ZMod r)) * ((j : ℕ) : ZMod r)) *
              zmodPow α (((j : ℕ) : ZMod r) * (t : ZMod r)) *
              zmodPow α (((j : ℕ) : ZMod r) * ((b + l : ℕ) : ZMod r)) =
              zmodPow α (((1 + t + l : ℕ) : ZMod r) * ((j : ℕ) : ZMod r)) := by
          rw [← zmodPow_add hα.pow_eq_one, ← zmodPow_add hα.pow_eq_one]
          congr 1; push_cast; ring
        rw [hwj, hptj]
        calc zmodPow α ((1 - (b : ZMod r)) * ((j : ℕ) : ZMod r)) *
              (f.coeff t * zmodPow α (((j : ℕ) : ZMod r) * (t : ZMod r))) *
              zmodPow α (((j : ℕ) : ZMod r) * ((b + l : ℕ) : ZMod r))
            = f.coeff t * (zmodPow α ((1 - (b : ZMod r)) * ((j : ℕ) : ZMod r)) *
                zmodPow α (((j : ℕ) : ZMod r) * (t : ZMod r)) *
                zmodPow α (((j : ℕ) : ZMod r) * ((b + l : ℕ) : ZMod r))) := by ring
          _ = f.coeff t * zmodPow α (((1 + t + l : ℕ) : ZMod r) * ((j : ℕ) : ZMod r)) := by
              rw [hzpow]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [← Finset.mul_sum]
      have hsum0 : (∑ j : Fin r,
          zmodPow α (((1 + t + l : ℕ) : ZMod r) * ((j : ℕ) : ZMod r))) = 0 := by
        rw [Fintype.sum_equiv (ZMod.finEquiv r).toEquiv _
          (fun z : ZMod r ↦ zmodPow α (((1 + t + l : ℕ) : ZMod r) * z))
          (fun j ↦ by
            have heqv : (ZMod.finEquiv r).toEquiv j = ZMod.finEquiv r j := rfl
            rw [heqv, ZMod.finEquiv_apply])]
        rw [sum_zmodPow_mul hα]
        have hne0 : ((1 + t + l : ℕ) : ZMod r) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne0
      rw [hsum0, mul_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [TauCeti.finrank_grsCode hpts_inj w hk, finrank_toFinLinearCode1D,
    (reedSolomon1D_finrank_and_minDist hα hr b hδ_pos hδ_le).1]

/-- **Canonical Reed–Solomon bridge for narrow-sense ($b = 1$) 1D Reed–Solomon codes**:
for $r = |F| - 1$ and $\alpha \in F$ a primitive $r$-th root of unity,
`toFinLinearCode1D (bchCode1D F r α 1 δ)` equals
`TauCeti.reedSolomonCode (fun j ↦ α ^ j) (r - δ + 1)`. -/
theorem toFinLinearCode1D_bchCode1D_one_eq_reedSolomonCode [NeZero r] {α : F}
    (hα : IsPrimitiveRoot α r) (hr : r = Fintype.card F - 1)
    {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    toFinLinearCode1D (bchCode1D F r α 1 δ) =
      TauCeti.reedSolomonCode (fun j : Fin r ↦ α ^ (j : ℕ)) (r - δ + 1) := by
  rw [toFinLinearCode1D_bchCode1D_eq_grsCode hα hr 1 hδ_pos hδ_le, TauCeti.reedSolomonCode_def]
  congr 1; ext j; simp

/-- **Corollary 4.8**: for a Reed–Solomon code $R = B_q(\alpha, \delta, b)$ of length $r = q - 1$
($1 \le \delta \le r$) and any $n \ge 1$ with $\gcd(n, q) = 1$ and $\alpha' \in U_n$,
$C = B_q((\alpha', \alpha), \{2\}, \{\delta\}, \{b\})$ satisfies $C = R_n$,
$\dim_{\mathbb{F}_q}(C) = (r - \delta + 1) n = n \cdot \dim_{\mathbb{F}_q}(R)$, and
$d(C) = sd_{(\alpha', \alpha)}^*(C) = sd^*(C) = \delta$. -/
theorem multiplied_reedSolomon_finrank_and_minDist [NeZero n] [NeZero r]
    {α' α : L} (hα' : IsPrimitiveRoot α' n) (hα : IsPrimitiveRoot α r)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hr : r = Fintype.card F - 1)
    (b : ℕ) {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    let R := bchCode1D F r α b δ
    let C := bchCode2D F n r (α', α) {1} (fun _ ↦ δ) (fun _ ↦ b)
    C = multipliedCode F n (α', α) R ∧ Module.finrank F C = (r - δ + 1) * n ∧
      Module.finrank F C = n * Module.finrank F R ∧
      minDist2D C = δ ∧ strongApparentDistCodeAt2D (α', α) C = δ ∧
      strongApparentDistCode2D L C = δ := by
  have hcop_r : Nat.Coprime r (Fintype.card F) := coprime_of_eq_sub_one hr
  obtain ⟨hdimR, hminR, hsupR, _, hoptR⟩ :=
    reedSolomon1D_finrank_and_minDist hα hr b hδ_pos hδ_le
  have hR_ne : bchCode1D F r α b δ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Module.finrank_zero_of_subsingleton] at hdimR; omega
  have hαp : IsBivariatePrimitiveRoot n r (α', α) :=
    (isBivariatePrimitiveRoot_def n r (α', α)).mpr ⟨hα', hα⟩
  have hC_eq : bchCode2D F n r (α', α) {1} (fun _ ↦ δ) (fun _ ↦ b) =
      multipliedCode F n (α', α) (bchCode1D F r α b δ) :=
    (multipliedCode_bchCode1D hα hcop_n hcop_r b δ).symm
  have hthm := multipliedCode_strongApparentDist_and_finrank hα' hoptR hcop_n hcop_r hR_ne
  have hminC := minDist2D_multipliedCode_eq_minDist1D hαp hcop_n hcop_r hR_ne
  dsimp only
  exact ⟨hC_eq, by rw [hC_eq, hthm.2.2, hdimR, mul_comm], by rw [hC_eq, hthm.2.2],
    by rw [hC_eq, hminC, hminR], by rw [hC_eq, hthm.1, hsupR], by rw [hC_eq, hthm.2.1, hsupR]⟩

/-- Every 1D Reed–Solomon code $R = B_q(\alpha, \delta, b)$ of length $r = q - 1$
($1 \le \delta \le r$) is an MDS code in the canonical sense `TauCeti.IsMDS`. -/
theorem isMDS_toLinearCode1D_reedSolomon [DecidableEq F] [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hr : r = Fintype.card F - 1)
    (b : ℕ) {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    TauCeti.IsMDS (toLinearCode1D (bchCode1D F r α b δ)) := by
  obtain ⟨hdim, hmin, _, _, _⟩ := reedSolomon1D_finrank_and_minDist hα hr b hδ_pos hδ_le
  rw [TauCeti.isMDS_def, Ne, toLinearCode1D_eq_bot_iff, finrank_toLinearCode1D, ZMod.card]
  have hmin' : Set.hammingMinDist
      (toLinearCode1D (bchCode1D F r α b δ) : Set (ZMod r → F)) = δ := by
    rw [minDist1D_def] at hmin; convert hmin
  exact ⟨fun hbot ↦ by rw [hbot, Module.finrank_zero_of_subsingleton] at hdim; omega, by omega⟩

/-- The `Fin r`-reindexed linear code `toFinLinearCode1D (bchCode1D F r α b δ)` of a 1D
Reed–Solomon code ($r = |F| - 1$, $1 \le \delta \le r$) is MDS in the canonical sense
`TauCeti.IsMDS`. -/
theorem isMDS_toFinLinearCode1D_reedSolomon [DecidableEq F] [NeZero r] {α : F}
    (hα : IsPrimitiveRoot α r) (hr : r = Fintype.card F - 1)
    (b : ℕ) {δ : ℕ} (hδ_pos : 1 ≤ δ) (hδ_le : δ ≤ r) :
    TauCeti.IsMDS (toFinLinearCode1D (bchCode1D F r α b δ)) := by
  rw [toFinLinearCode1D_bchCode1D_eq_grsCode hα hr b hδ_pos hδ_le]
  refine TauCeti.isMDS_grsCode (fun i j hij ↦ ?_) _ (by omega) (by rw [Fintype.card_fin]; omega)
  have hi : α ^ (i : ℕ) = zmodPow α ((i : ℕ) : ZMod r) := by
    rw [zmodPow_def, ZMod.val_natCast_of_lt i.isLt]
  have hj : α ^ (j : ℕ) = zmodPow α ((j : ℕ) : ZMod r) := by
    rw [zmodPow_def, ZMod.val_natCast_of_lt j.isLt]
  have hz := zmodPow_injective hα (hi.symm.trans (hij.trans hj))
  rw [← ZMod.finEquiv_apply, ← ZMod.finEquiv_apply] at hz
  exact (ZMod.finEquiv r).injective hz

/-- **Non-MDS property of multiplied Reed–Solomon codes**: for any $n > 1$ (with
$\gcd(n, q) = 1$) and $2 \le \delta \le r = q - 1$,
$C = B_q((\alpha', \alpha), \{2\}, \{\delta\}, \{b\})$ satisfies
$(n r + 1) - (d(C) + \dim_{\mathbb{F}_q}(C)) = (n - 1)(\delta - 1) > 0$, so is never MDS in the
canonical sense `TauCeti.IsMDS`. -/
theorem not_isMDS_toLinearCode2D_multiplied_reedSolomon [DecidableEq F] [NeZero n] [NeZero r]
    {α' α : L} (hα' : IsPrimitiveRoot α' n) (hα : IsPrimitiveRoot α r)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hr : r = Fintype.card F - 1)
    (hn : 1 < n) (b : ℕ) {δ : ℕ} (hδ : 1 < δ) (hδ_le : δ ≤ r) :
    ¬ TauCeti.IsMDS (toLinearCode2D (bchCode2D F n r (α', α) {1} (fun _ ↦ δ) (fun _ ↦ b))) := by
  obtain ⟨_, hdim, _, hmin, _, _⟩ :=
    multiplied_reedSolomon_finrank_and_minDist hα' hα hcop_n hr b (by omega) hδ_le
  rw [TauCeti.isMDS_def, finrank_toLinearCode2D, Fintype.card_prod, ZMod.card, ZMod.card]
  rintro ⟨_, hmds⟩
  have hmin' : Set.hammingMinDist
      (toLinearCode2D (bchCode2D F n r (α', α) {1} (fun _ ↦ δ) (fun _ ↦ b)) :
        Set (ZMod n × ZMod r → F)) = δ := by
    rw [minDist2D_def] at hmin; convert hmin
  rw [hdim, hmin'] at hmds
  have h1 : (r - δ + 1) * n + (δ - 1) * n = r * n := by rw [← Nat.add_mul]; congr 1; omega
  have h2 : δ + (n - 1) * (δ - 1) = (δ - 1) * n + 1 := by
    zify [show 1 ≤ n by omega, show 1 ≤ δ by omega]; ring
  have hpos : 0 < (n - 1) * (δ - 1) := Nat.mul_pos (by omega) (by omega)
  linarith [mul_comm n r]

/-- **Example 4.9**: for $RS(255, 223) = B_{2^8}(\alpha, 33, 0)$ over $\mathbb{F}_{2^8}$
multiplied by $n = 5$, $C_5 = B_{2^8}((\alpha', \alpha), \{2\}, \{33\}, \{0\})$ in
$\mathbb{F}_{2^8}(5, 255)$ has $\dim(R) = 223$, $\dim(C_5) = 1115$,
$d(C_5) = sd_{(\alpha', \alpha)}^*(C_5) = sd^*(C_5) = 33$, and is not MDS. -/
theorem example_4_9_reedSolomon_255_223 [DecidableEq F] (hF : Fintype.card F = 256)
    {α' α : L} (hα' : IsPrimitiveRoot α' 5) (hα : IsPrimitiveRoot α 255) :
    let R := bchCode1D F 255 α 0 33
    let C5 := bchCode2D F 5 255 (α', α) {1} (fun _ ↦ 33) (fun _ ↦ 0)
    Module.finrank F R = 223 ∧ minDist1D R = 33 ∧ C5 = multipliedCode F 5 (α', α) R ∧
      Module.finrank F C5 = 1115 ∧ minDist2D C5 = 33 ∧
      strongApparentDistCodeAt2D (α', α) C5 = 33 ∧ strongApparentDistCode2D L C5 = 33 ∧
      ¬ TauCeti.IsMDS (toLinearCode2D C5) := by
  have hcop5 : Nat.Coprime 5 (Fintype.card F) := by rw [hF]; decide
  have hr255 : (255 : ℕ) = Fintype.card F - 1 := by rw [hF]
  obtain ⟨hdimR, hminR, _, _, _⟩ :=
    reedSolomon1D_finrank_and_minDist (F := F) (δ := 33) hα hr255 0 (by decide) (by decide)
  obtain ⟨hC_eq, hdimC, _, hminC, hatC, hsupC⟩ :=
    multiplied_reedSolomon_finrank_and_minDist (F := F) (δ := 33)
      hα' hα hcop5 hr255 0 (by decide) (by decide)
  exact ⟨hdimR, hminR, hC_eq, hdimC, hminC, hatC, hsupC,
    not_isMDS_toLinearCode2D_multiplied_reedSolomon (F := F) (δ := 33)
      hα' hα hcop5 hr255 (by decide) 0 (by decide) (by decide)⟩

/-- Concrete non-vacuity witness for Example 4.9 in $F = L = \mathrm{GaloisField}\ 2\ 8$
($|\mathbb{F}_{2^8}| = 256$). -/
theorem exists_example_4_9_witness :
    let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
    let _ : DecidableEq (GaloisField 2 8) := Classical.decEq (GaloisField 2 8)
    ∃ α' α : GaloisField 2 8,
      IsPrimitiveRoot α' 5 ∧ IsPrimitiveRoot α 255 ∧
      let R := bchCode1D (GaloisField 2 8) 255 α 0 33
      let C5 := bchCode2D (GaloisField 2 8) 5 255 (α', α) {1} (fun _ ↦ 33) (fun _ ↦ 0)
      Module.finrank (GaloisField 2 8) R = 223 ∧ minDist1D R = 33 ∧
        C5 = multipliedCode (GaloisField 2 8) 5 (α', α) R ∧
        Module.finrank (GaloisField 2 8) C5 = 1115 ∧ minDist2D C5 = 33 ∧
        strongApparentDistCodeAt2D (α', α) C5 = 33 ∧
        strongApparentDistCode2D (GaloisField 2 8) C5 = 33 ∧
        ¬ TauCeti.IsMDS (toLinearCode2D C5) := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  let _ : DecidableEq (GaloisField 2 8) := Classical.decEq (GaloisField 2 8)
  have hcardN : Nat.card (GaloisField 2 8) = 256 := by simpa using GaloisField.card 2 8 (by decide)
  have hcard : Fintype.card (GaloisField 2 8) = 256 := Nat.card_eq_fintype_card.symm.trans hcardN
  obtain ⟨α', hα'⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (GaloisField 2 8)
    (k := 5) (by decide) (by rw [hcardN]; decide)
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (GaloisField 2 8)
    (k := 255) (by decide) (by rw [hcardN])
  exact ⟨α', α, hα', hα, example_4_9_reedSolomon_255_223 hcard hα' hα⟩

end ReedSolomonAndProposition47

end Papers.arxiv_2402_04295
