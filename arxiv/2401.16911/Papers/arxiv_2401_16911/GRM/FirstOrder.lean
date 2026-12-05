module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.Basic
public import Papers.arxiv_2401_16911.GRM.ParityDuality
public import Papers.arxiv_2401_16911.AbelianCode.InformationSets
public import Papers.arxiv_2401_16911.CyclotomicWeight.Reduction

/-!
# Information Sets for First-Order Generalized Reed-Muller Codes

Formalization of Section V.A (*First-order GRM codes*, `main.tex` lines 327–382) of José Joaquín
Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* Divisibility $a \mid m$ for $a = \mathrm{Ord}_{r_1}(q)$ (`orderOf_natCast_dvd_of_addEquiv`,
  `main.tex` lines 329–330).
* **Lemma 17** (`main.tex` lines 354–361): $D(R_q^*(m(q - 1) - 2, m)) = \Omega(1) = C_{q^m - 1}(1)$
  admits $\overline{D^*} = \mathcal{U} = \{1\}$.
* **Theorem 18** (`\label{teorema1order}`, `main.tex` lines 366–370):
  `isCheckPositions_puncturedGRMCode_dual_firstOrder`, proving $T^{-1}(\Gamma)$ is a set of
  check positions for $R_q^*(m(q - 1) - 2, m)$ where $\Gamma = \{(i_1, i_2) \mid 0 \le i_1 < a,\,
  0 \le i_2 < m / a\}$ and $a = \mathrm{Ord}_{r_1}(q)$.
* **Corollary 19** (`\label{corolario1order}`, `main.tex` lines 374–379):
  `isInformationSet_grmCode_firstOrder` ($\{0\} \cup \{\alpha^i \mid i \in T^{-1}(\Gamma)\}$ for
  $R_q(1, m)$) and `isInformationSet_grmCode_dual_firstOrder` ($\{\alpha^i \mid i \notin
  T^{-1}(\Gamma)\}$ for $R_q(m(q - 1) - 2, m)$).

## Main declarations

* `Papers.«arxiv-2401.16911».orderOf_natCast_dvd_of_dvd_pow_sub_one`,
  `Papers.«arxiv-2401.16911».orderOf_natCast_dvd_of_addEquiv`.
* `Papers.«arxiv-2401.16911».puncturedGRMDefiningSet_dual_firstOrder_eq_cyclotomicCoset`,
  `Papers.«arxiv-2401.16911».isSuitableRepresentatives_singleton_one_firstOrder`,
  `Papers.«arxiv-2401.16911».isEquivRepresentatives_singleton_one`.
* `Papers.«arxiv-2401.16911».firstOrderCheckDiagram`,
  `Papers.«arxiv-2401.16911».abelianCheckPositions_firstOrder`,
  `Papers.«arxiv-2401.16911».isCheckPositions_puncturedGRMCode_dual_firstOrder`.
* `Papers.«arxiv-2401.16911».isInformationSet_grmCode_firstOrder`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_dual_firstOrder`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_firstOrder_field`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_dual_firstOrder_field`.

## Source correspondence

* `main.tex`: Section V (`\label{mainsection}`, lines 327–346)
  and Section V.A (lines 348–382), including Lemma 17, Theorem 18 (`\label{teorema1order}`), and
  Corollary 19 (`\label{corolario1order}`).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Multiplicative order $a = \mathrm{Ord}_{r_1}(q)$ and $a \mid m$ -/

section FirstOrderGRM

variable {F E : Type*} {q m n r r₁ r₂ : ℕ}

/-- If $r_1 \mid q^m - 1$ with $q > 1$ and $r_1 > 0$, then the multiplicative order
$a = \mathrm{Ord}_{r_1}(q)$ divides $m$. -/
theorem orderOf_natCast_dvd_of_dvd_pow_sub_one {q m r₁ : ℕ} (hq : 1 < q)
    (hdvd : r₁ ∣ q ^ m - 1) :
    orderOf (q : ZMod r₁) ∣ m := by
  refine orderOf_dvd_of_pow_eq_one ?_
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hcast : ((q ^ m - 1 : ℕ) : ZMod r₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow : (q : ZMod r₁) ^ m = ((q ^ m : ℕ) : ZMod r₁) := by push_cast; rfl
  rw [hpow, ← Nat.sub_add_cancel h1, Nat.cast_add, hcast, zero_add, Nat.cast_one]

/-- If $T : \mathbb{Z}_{q^m - 1} \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$, then
$r_1 \mid q^m - 1$ and hence $a = \mathrm{Ord}_{r_1}(q) \mid m$. -/
theorem orderOf_natCast_dvd_of_addEquiv {q m r₁ r₂ : ℕ} (hq : 1 < q)
    [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) :
    orderOf (q : ZMod r₁) ∣ m := by
  have hcard : q ^ m - 1 = r₁ * r₂ := by
    simpa [ZMod.card, Fintype.card_prod] using Fintype.card_congr T.toEquiv
  exact orderOf_natCast_dvd_of_dvd_pow_sub_one hq ⟨r₂, hcard⟩

private lemma coprime_fst_of_addEquiv_pow_sub_one (hq : 1 < q) (hm : 0 < m)
    [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) :
    Nat.Coprime q r₁ := by
  have hcard : q ^ m - 1 = r₁ * r₂ := by
    simpa [ZMod.card, Fintype.card_prod] using Fintype.card_congr T.toEquiv
  exact (coprime_pow_sub_one hq hm).coprime_dvd_right ⟨r₂, hcard⟩

/-- Under any additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$, the first coordinate $(T(1))_1$ is a unit in $\mathbb{Z}_{r_1}$, so
$|C_{r_1}((T(1))_1)| = |C_{r_1}(1)|$. -/
theorem card_cyclotomicCoset_fst_one [NeZero n] [NeZero r₁]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) :
    (ZMod.cyclotomicCoset r₁ q (T 1).1).card = (ZMod.cyclotomicCoset r₁ q 1).card := by
  simpa using ZMod.card_cyclotomicCoset_mul_of_isUnit (isUnit_fst_one_addEquiv T) 1

/-- When $\gcd(q, r_1) = 1$, $|C_{r_1}((T(1))_1)| = \mathrm{Ord}_{r_1}(q)$. -/
theorem card_cyclotomicCoset_fst_one_eq_orderOf [NeZero n] [NeZero r₁]
    (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) :
    (ZMod.cyclotomicCoset r₁ q (T 1).1).card = orderOf (q : ZMod r₁) := by
  rw [card_cyclotomicCoset_fst_one T, ZMod.card_cyclotomicCoset_one hq₁]

/-! ### 2. First-order defining set $D^* = \Omega(1) = C_n(1)$ and singleton representatives -/

/-- For $1 < q$, $0 < m$, and $1 < m(q - 1)$, the punctured defining set of the dual first-order
GRM code $R_q^*(m(q - 1) - 2, m)$ equals the weight-$1$ shell $\Omega(1)$. -/
theorem puncturedGRMDefiningSet_dual_firstOrder_eq_weightShell [NeZero (q ^ m - 1)]
    (hq : 1 < q) (h1 : 1 < m * (q - 1)) :
    puncturedGRMDefiningSet q m (m * (q - 1) - 2) = weightShell q m 1 := by
  ext i
  rw [mem_puncturedGRMDefiningSet_iff, mem_weightShell_iff]
  refine ⟨fun ⟨hpos, hlt⟩ ↦ ⟨hpos, ?_⟩, fun ⟨hpos, heq⟩ ↦ ⟨hpos, by omega⟩⟩
  have hwt_pos : 0 < qWeight q i.val := (qWeight_pos_iff hq).mpr hpos
  omega

/-- For $1 < q$, $0 < m$, and $1 < m(q - 1)$, the punctured defining set of $R_q^*(m(q - 1) - 2, m)$
is the single $q$-cyclotomic coset $C_{q^m - 1}(1)$. -/
theorem puncturedGRMDefiningSet_dual_firstOrder_eq_cyclotomicCoset [NeZero (q ^ m - 1)]
    (hq : 1 < q) (hm : 0 < m) (h1 : 1 < m * (q - 1)) :
    puncturedGRMDefiningSet q m (m * (q - 1) - 2) = ZMod.cyclotomicCoset (q ^ m - 1) q 1 := by
  rw [puncturedGRMDefiningSet_dual_firstOrder_eq_weightShell hq h1]
  by_cases hm1 : m = 1
  · subst hm1
    rw [one_mul] at h1
    rw [cyclotomicCoset_one_eq_image_range hq hm]
    ext x
    simp only [mem_weightShell_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx_pos, hx_wt⟩
      obtain ⟨k, hk⟩ := (qWeight_eq_one_iff hq).mp hx_wt
      have hx_lt : x.val < q - 1 := by simpa only [pow_one] using ZMod.val_lt x
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hq_le : q ≤ q ^ k := Nat.le_self_pow hk_ne q
        omega
      rw [hk0, pow_zero] at hk
      have hgt1 : 1 < q ^ 1 - 1 := by simp; omega
      have : Fact (1 < q ^ 1 - 1) := ⟨hgt1⟩
      exact ⟨0, Nat.zero_lt_one, ZMod.val_injective (q ^ 1 - 1)
        (by rw [pow_zero, ZMod.val_one]; exact hk.symm)⟩
    · rintro ⟨k, hk, rfl⟩
      have hk0 : k = 0 := by omega
      subst hk0
      have hgt1 : 1 < q ^ 1 - 1 := by simp; omega
      have : Fact (1 < q ^ 1 - 1) := ⟨hgt1⟩
      rw [pow_zero, ZMod.val_one]
      exact ⟨Nat.zero_lt_one, by simpa using qWeight_pow (q := q) (i := 0) hq⟩
  · have hm_gt : 1 < m := by omega
    rw [weightShell_one_eq_weightOneSet hq hm_gt, cyclotomicCoset_one_eq_weightOneSet hq hm]

/-- A singleton $\{a\}$ is a complete set of $q$-cyclotomic coset representatives of its own
$q$-cyclotomic coset $C_r(a)$. -/
theorem isCyclotomicCosetRepresentatives_singleton [NeZero r] (q : ℕ) (a : ZMod r) :
    IsCyclotomicCosetRepresentatives q r (ZMod.cyclotomicCoset r q a) ({a} : Finset (ZMod r)) := by
  rw [isCyclotomicCosetRepresentatives_iff]
  refine ⟨Finset.singleton_subset_iff.mpr (ZMod.self_mem_cyclotomicCoset r q a),
    fun x hx ↦ ⟨a, Finset.mem_singleton_self a, hx⟩, fun x hx y hy _ ↦ ?_⟩
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

/-- For a single $q$-cyclotomic coset $C_n(a)$, the singleton $\overline{D^*} = \{a\}$ is a
suitable set of representatives with respect to any additive isomorphism
$T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$. -/
theorem isSuitableRepresentatives_singleton [NeZero n] [NeZero r₁] [NeZero r₂]
    (q : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    IsSuitableRepresentatives q n r₁ r₂ T
      (ZMod.cyclotomicCoset n q a) ({a} : Finset (ZMod n)) := by
  rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst,
    image_fst_cyclotomicCoset_eq, Finset.image_singleton]
  exact ⟨isCyclotomicCosetRepresentatives_singleton q a,
    isCyclotomicCosetRepresentatives_singleton q (T a).1⟩

/-- For $1 < q$, $0 < m$, and $1 < m(q - 1)$, $\overline{D^*} = \{1\}$ is a suitable set of
representatives for the punctured defining set of $R_q^*(m(q - 1) - 2, m)$. -/
theorem isSuitableRepresentatives_singleton_one_firstOrder (hq : 1 < q) (hm : 0 < m)
    (h1 : 1 < m * (q - 1)) [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) :
    IsSuitableRepresentatives q (q ^ m - 1) r₁ r₂ T
      (puncturedGRMDefiningSet q m (m * (q - 1) - 2)) ({1} : Finset (ZMod (q ^ m - 1))) := by
  rw [puncturedGRMDefiningSet_dual_firstOrder_eq_cyclotomicCoset hq hm h1]
  exact isSuitableRepresentatives_singleton q T 1

/-- For a singleton $\overline{D^*} = \{a\}$, $\mathcal{U} = \{a\}$ is a complete set of
$T_1$-equivalence representatives. -/
theorem isEquivRepresentatives_singleton (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    IsEquivRepresentatives T ({a} : Finset (ZMod n)) ({a} : Finset (ZMod n)) := by
  rw [isEquivRepresentatives_iff]
  refine ⟨Finset.Subset.refl _, fun x hx ↦ ⟨a, Finset.mem_singleton_self a, ?_⟩,
    fun u hu v hv _ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hx]
  · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]

/-- Specialization of `isEquivRepresentatives_singleton` at $a = 1$. -/
theorem isEquivRepresentatives_singleton_one (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) :
    IsEquivRepresentatives T ({1} : Finset (ZMod n)) ({1} : Finset (ZMod n)) :=
  isEquivRepresentatives_singleton T 1

/-- The $T_1$-equivalence class $\mathcal{O}(a)$ of $a$ in $\{a\}$ is $\{a\}$. -/
@[simp]
theorem equivClassO_singleton (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    equivClassO T ({a} : Finset (ZMod n)) a = {a} := by
  ext x
  simp only [mem_equivClassO_iff, Finset.mem_singleton, and_iff_left_iff_imp]
  intro h; rw [h]

/-- For $\overline{D^*} = \{1\}$, the orbit multiplicity $M(1)$ equals
$|C_n(1)| / |C_{r_1}(1)|$. -/
theorem orbitMultiplicity_singleton_one [NeZero n] [NeZero r₁]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) :
    orbitMultiplicity q n r₁ r₂ T ({1} : Finset (ZMod n)) 1 =
      (ZMod.cyclotomicCoset n q 1).card / (ZMod.cyclotomicCoset r₁ q 1).card := by
  rw [orbitMultiplicity_def, equivClassO_singleton, Finset.sum_singleton,
    card_cyclotomicCoset_fst_one T]

/-- When $n = q^m - 1$ with $1 < q$, $0 < m$, and $\gcd(q, r_1) = 1$, the orbit multiplicity
$M(1)$ for $\overline{D^*} = \{1\}$ equals $m / a$, where $a = \mathrm{Ord}_{r_1}(q)$. -/
theorem orbitMultiplicity_singleton_one_pow_sub_one (hq : 1 < q) (hm : 0 < m)
    [NeZero (q ^ m - 1)] [NeZero r₁] (hq₁ : Nat.Coprime q r₁)
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) :
    orbitMultiplicity q (q ^ m - 1) r₁ r₂ T ({1} : Finset (ZMod (q ^ m - 1))) 1 =
      m / orderOf (q : ZMod r₁) := by
  rw [orbitMultiplicity_singleton_one, card_cyclotomicCoset_one_pow_sub_one hq hm,
    ZMod.card_cyclotomicCoset_one hq₁]

/-! ### 3. First-order check diagram and information sets -/

/-- The rectangular check-position diagram
$\Gamma = \{(i_1, i_2) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \mid 0 \le i_1 < a,\,
0 \le i_2 < m / a\}$ for first-order Generalized Reed-Muller codes. -/
def firstOrderCheckDiagram (r₁ r₂ a m : ℕ) [NeZero r₁] [NeZero r₂] :
    Finset (ZMod r₁ × ZMod r₂) :=
  Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦ i.1.val < a ∧ i.2.val < m / a)

/-- Defining equation for `firstOrderCheckDiagram`. -/
theorem firstOrderCheckDiagram_def (r₁ r₂ a m : ℕ) [NeZero r₁] [NeZero r₂] :
    firstOrderCheckDiagram r₁ r₂ a m =
      Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦ i.1.val < a ∧ i.2.val < m / a) := by
  rw [firstOrderCheckDiagram]

@[simp, grind =]
theorem mem_firstOrderCheckDiagram_iff [NeZero r₁] [NeZero r₂] {a m : ℕ}
    {i : ZMod r₁ × ZMod r₂} :
    i ∈ firstOrderCheckDiagram r₁ r₂ a m ↔ i.1.val < a ∧ i.2.val < m / a := by
  simp [firstOrderCheckDiagram]

/-- For $\overline{D^*} = \mathcal{U} = \{1\}$ and $n = q^m - 1$ ($1 < q, 0 < m$), the general
abelian check-position set `abelianCheckPositions` simplifies to the rectangle
`firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m`. -/
theorem abelianCheckPositions_firstOrder (hq : 1 < q) (hm : 0 < m)
    [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) :
    abelianCheckPositions q (q ^ m - 1) r₁ r₂ T
      ({1} : Finset (ZMod (q ^ m - 1))) ({1} : Finset (ZMod (q ^ m - 1))) =
      firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m := by
  have hq₁ : Nat.Coprime q r₁ := coprime_fst_of_addEquiv_pow_sub_one hq hm T
  ext i
  rw [mem_abelianCheckPositions_iff, mem_firstOrderCheckDiagram_iff]
  simp only [Finset.mem_singleton, exists_eq_left,
    orbitMultiplicity_singleton_one_pow_sub_one hq hm hq₁ T]
  have hwidth :
      cumulativeWidth q (q ^ m - 1) r₁ r₂ T ({1} : Finset (ZMod (q ^ m - 1)))
        ({1} : Finset (ZMod (q ^ m - 1))) (m / orderOf (q : ZMod r₁)) =
        orderOf (q : ZMod r₁) := by
    rw [cumulativeWidth_def]
    have hfilter :
        (({1} : Finset (ZMod (q ^ m - 1))).filter (fun u ↦
          m / orderOf (q : ZMod r₁) ≤
            orbitMultiplicity q (q ^ m - 1) r₁ r₂ T ({1} : Finset (ZMod (q ^ m - 1))) u)) =
        {1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      rw [orbitMultiplicity_singleton_one_pow_sub_one hq hm hq₁ T]
    rw [hfilter, Finset.sum_singleton, card_cyclotomicCoset_fst_one_eq_orderOf hq₁ T]
  rw [hwidth, and_comm]

/-- Over a finite field $F$ of cardinality $q$ with $0 < m$ and $1 < m(q - 1)$, for any additive
isomorphism $T : \mathbb{Z}_{q^m - 1} \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ and
primitive $(q^m - 1)$-th root of unity $\alpha \in E$, the preimage $T^{-1}(\Gamma)$ of
$\Gamma = \mathrm{firstOrderCheckDiagram}\ r_1\ r_2\ a\ m$ with $a = \mathrm{Ord}_{r_1}(q)$ is a
set of check positions for the punctured dual first-order GRM code $R_q^*(m(q - 1) - 2, m)$. -/
theorem isCheckPositions_puncturedGRMCode_dual_firstOrder [Field F] [Fintype F] [Field E]
    [Algebra F E] [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (hq : Fintype.card F = q) (hm : 0 < m) (h1 : 1 < m * (q - 1))
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    IsCheckPositions (puncturedGRMCode F q m (m * (q - 1) - 2) α)
      (T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
        Set (ZMod r₁ × ZMod r₂))) := by
  subst hq
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hqn : Nat.Coprime (Fintype.card F) (Fintype.card F ^ m - 1) :=
    coprime_pow_sub_one hq1 hm
  have hq₁ : Nat.Coprime (Fintype.card F) r₁ :=
    coprime_fst_of_addEquiv_pow_sub_one hq1 hm T
  rw [← abelianCheckPositions_firstOrder hq1 hm T, puncturedGRMCode_def]
  exact isCheckPositions_preimage_abelianCheckPositions hqn hq₁ T hα
    (isCyclotomicCosetClosed_puncturedGRMDefiningSet hq1 hm _)
    (isSuitableRepresentatives_singleton_one_firstOrder hq1 hm h1 T)
    (isEquivRepresentatives_singleton_one T)

/-- Under the hypotheses of `isCheckPositions_puncturedGRMCode_dual_firstOrder`, the set
$\{0\} \cup \{\alpha^i \mid i \in T^{-1}(\Gamma)\}$ (represented on `Option (ZMod (q ^ m - 1))` by
`insert none (some '' (T ⁻¹' Γ))`) is an information set for the first-order Generalized
Reed-Muller code $R_q(1, m)$. -/
theorem isInformationSet_grmCode_firstOrder [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (hq : Fintype.card F = q) (hm : 0 < m) (h1 : 1 < m * (q - 1))
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    TauCeti.IsInformationSet (grmCode F q m 1 α)
      (insert none (some '' (T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
        Set (ZMod r₁ × ZMod r₂))))) := by
  have hdual :
      grmCode F q m 1 α =
        (TauCeti.parityExtension (puncturedGRMCode F q m (m * (q - 1) - 2) α)).euclideanDual := by
    have hm_sub : m * (q - 1) - 2 < m * (q - 1) := by omega
    rw [← grmCode_eq_parityExtension_puncturedGRMCode hm_sub α,
      ← euclideanDual_grmCode_one hq hm h1 hα, Submodule.euclideanDual_euclideanDual]
  rw [hdual, isInformationSet_euclideanDual_parityExtension_insert_none_iff]
  exact isCheckPositions_puncturedGRMCode_dual_firstOrder hq hm h1 T hα

/-- Under the hypotheses of `isCheckPositions_puncturedGRMCode_dual_firstOrder`, the complement
$\{\alpha^i \mid i \notin T^{-1}(\Gamma)\}$ (represented on `Option (ZMod (q ^ m - 1))` by
`some '' (T ⁻¹' Γ)ᶜ`) is an information set for the dual first-order Generalized Reed-Muller code
$R_q(m(q - 1) - 2, m)$. -/
theorem isInformationSet_grmCode_dual_firstOrder [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (hq : Fintype.card F = q) (hm : 0 < m) (h1 : 1 < m * (q - 1))
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    TauCeti.IsInformationSet (grmCode F q m (m * (q - 1) - 2) α)
      (some '' (T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
        Set (ZMod r₁ × ZMod r₂)))ᶜ) := by
  have hm_sub : m * (q - 1) - 2 < m * (q - 1) := by omega
  rw [grmCode_eq_parityExtension_puncturedGRMCode hm_sub α,
    isInformationSet_parityExtension_image_some_iff, ← isCheckPositions_iff]
  exact isCheckPositions_puncturedGRMCode_dual_firstOrder hq hm h1 T hα

/-- On the extension field $E$ under `hcard : Fintype.card E = (q ^ m - 1) + 1`, the set
$\{0\} \cup \{\alpha^i \mid i \in T^{-1}(\Gamma)\} \subseteq E$ is literally an information set for
`grmCode F q m 1 α` transferred onto `E` via `(fieldExpEnum (q ^ m - 1) hα hcard).symm`. -/
theorem isInformationSet_grmCode_firstOrder_field [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (hq : Fintype.card F = q) (hm : 0 < m) (h1 : 1 < m * (q - 1))
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) (hcard : Fintype.card E = (q ^ m - 1) + 1) :
    TauCeti.IsInformationSet
        (TauCeti.reindex (grmCode F q m 1 α) (fieldExpEnum (q ^ m - 1) hα hcard).symm)
        (insert (0 : E) ((fun i : ZMod (q ^ m - 1) ↦ α ^ i.val) ''
          (T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
            Set (ZMod r₁ × ZMod r₂))))) := by
  let S := T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
    Set (ZMod r₁ × ZMod r₂))
  rw [← fieldExpEnum_image_insert_none hα hcard S,
    Equiv.image_eq_preimage_symm (fieldExpEnum (q ^ m - 1) hα hcard),
    TauCeti.isInformationSet_reindex_iff]
  exact isInformationSet_grmCode_firstOrder hq hm h1 T hα

/-- On the extension field $E$ under `hcard : Fintype.card E = (q ^ m - 1) + 1`, the set
$\{\alpha^i \mid i \notin T^{-1}(\Gamma)\} \subseteq E$ is literally an information set for
`grmCode F q m (m * (q - 1) - 2) α` transferred onto `E` via
`(fieldExpEnum (q ^ m - 1) hα hcard).symm`. -/
theorem isInformationSet_grmCode_dual_firstOrder_field [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [NeZero (q ^ m - 1)] [NeZero r₁] [NeZero r₂]
    (hq : Fintype.card F = q) (hm : 0 < m) (h1 : 1 < m * (q - 1))
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) (hcard : Fintype.card E = (q ^ m - 1) + 1) :
    TauCeti.IsInformationSet
        (TauCeti.reindex (grmCode F q m (m * (q - 1) - 2) α)
          (fieldExpEnum (q ^ m - 1) hα hcard).symm)
        ((fun i : ZMod (q ^ m - 1) ↦ α ^ i.val) ''
          (T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
            Set (ZMod r₁ × ZMod r₂)))ᶜ) := by
  let S := (T ⁻¹' (firstOrderCheckDiagram r₁ r₂ (orderOf (q : ZMod r₁)) m :
    Set (ZMod r₁ × ZMod r₂)))ᶜ
  rw [← fieldExpEnum_image_some hα hcard S,
    Equiv.image_eq_preimage_symm (fieldExpEnum (q ^ m - 1) hα hcard),
    TauCeti.isInformationSet_reindex_iff]
  exact isInformationSet_grmCode_dual_firstOrder hq hm h1 T hα

end FirstOrderGRM

end Papers.arxiv_2401_16911
