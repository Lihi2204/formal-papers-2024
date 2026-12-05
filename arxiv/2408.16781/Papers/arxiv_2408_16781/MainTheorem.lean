module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A result on the
   Chermak-Delgado measure of a finite group", arXiv:2408.16781 (2024-08-15),
   https://arxiv.org/abs/2408.16781. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16781.Defs

import PaperLib.GroupTheory.Order.MinMax
import TauCeti.GroupTheory.PGroup

/-!
# Characterization of Finite Groups with Constant Chermak–Delgado Measure
(`arXiv:2408.16781`, Section 2)

Formalization of the main theorem of Marius Tărnăuceanu, "A result on the Chermak-Delgado measure
of a finite group" (`arXiv:2408.16781`, Section 1 statement and Section 2 proof):

If $G$ is a finite group all of whose nontrivial cyclic subgroups $H \in C(G)^*$ have the same
Chermak–Delgado measure $m_G(H)$, then:

1. **Prime-power reduction**: comparing central subgroups of Sylow subgroups across distinct prime
   factors shows that $G$ is a $p$-group for a prime $p$ (specifically $p = \mathrm{minFac}|G|$ when
   $G$ is nontrivial, and $p = 2$ when $G$ is trivial).
2. **Central exponent $p$ and common measure value**: no central element can have order $p^s$ with
   $s \ge 2$ (otherwise $m_G(\langle a \rangle) > m_G(\langle a^p \rangle)$), so $a^p = 1$ for
   every $a \in Z(G)$ (hence $Z(G) \le \Omega_1(G)$) and the common measure on $C(G)^*$ is
   $p \cdot \lvert G \rvert$.
3. **TH-$p$-group identity $\Omega_1(G) = Z(G)$**: any non-central element $x$ of order $p$ would
   satisfy $C_G(\langle x \rangle) \ne G$ and thus $m_G(\langle x \rangle) < p \cdot \lvert G
   \rvert$; hence $G$ is a TH-$p$-group with $\Omega_1(G) = Z(G)$.
4. **Exponent–center inequality**: picking $b \in G$ of order $\exp(G) = p^m$ via nilpotent
   exponent attainment and bounding $\lvert \langle b \rangle Z(G) \rvert \le \lvert C_G(\langle b
   \rangle) \rvert$ with $\lvert \langle b \rangle \cap Z(G) \rvert \le p$ yields $k + 2m \le n +
   2$, i.e., $k \le n - 2m + 2$ in $\mathbb{Z}$, where $\lvert G \rvert = p^n$, $\exp(G) = p^m$,
   and $\lvert Z(G) \rvert = p^k$.

## Main declarations

- `Papers.arxiv_2408_16781.isPGroup_minFac_of_chermakDelgadoMeasure_const`: nontrivial finite
  groups with constant measure on $C(G)^*$ are $p$-groups for
  $p = (\mathrm{Nat.card}\; G).\mathrm{minFac}$.
- `Papers.arxiv_2408_16781.exists_prime_isPGroup_of_chermakDelgadoMeasure_const`: every finite
  group with constant measure on $C(G)^*$ is a $p$-group for some prime $p$.
- `Papers.arxiv_2408_16781.pow_prime_eq_one_of_mem_center_of_chermakDelgadoMeasure_const`,
  `Papers.arxiv_2408_16781.center_le_ohm_one_of_chermakDelgadoMeasure_const`: every central
  element satisfies $a^p = 1$ and $Z(G) \le \Omega_1(G)$.
- `Papers.arxiv_2408_16781.chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic`:
  the common Chermak–Delgado measure on $C(G)^*$ equals $p \cdot \mathrm{Nat.card}\; G$.
- `Papers.arxiv_2408_16781.isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const`:
  $G$ is a TH-$p$-group and $\Omega_1(G) = Z(G)$.
- `Papers.arxiv_2408_16781.center_exp_add_two_mul_le_of_chermakDelgadoMeasure_const`,
  `Papers.arxiv_2408_16781.center_exp_le_of_chermakDelgadoMeasure_const`: exponent–center
  inequalities $k + 2m \le n + 2$ in $\mathbb{N}$ and
  $(k : \mathbb{Z}) \le (n : \mathbb{Z}) - 2(m : \mathbb{Z}) + 2$ in $\mathbb{Z}$.
- `Papers.arxiv_2408_16781.exists_isTHPGroup_and_exponents_le_of_chermakDelgadoMeasure_const`,
  `Papers.arxiv_2408_16781.isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const_thm`:
  bundled existential and literal main theorem statements for arbitrary finite groups.

## Source correspondence

- `main.tex` (Section 1, lines 71–75; Section 2, lines 94–115):
  - Prime-power reduction (lines 97–98):
    `Papers.arxiv_2408_16781.isPGroup_minFac_of_chermakDelgadoMeasure_const`,
    `Papers.arxiv_2408_16781.exists_prime_isPGroup_of_chermakDelgadoMeasure_const`.
  - Central elements have $a^p = 1$ and common measure $p^{n+1}$ (lines 99–102):
    `Papers.arxiv_2408_16781.pow_prime_eq_one_of_mem_center_of_chermakDelgadoMeasure_const`,
    `Papers.arxiv_2408_16781.center_le_ohm_one_of_chermakDelgadoMeasure_const`,
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic`.
  - TH-$p$-group conclusion $\Omega_1(G) = Z(G)$ (lines 104–107):
    `Papers.arxiv_2408_16781.isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const`.
  - Inequality $k \le n - 2m + 2$ (lines 109–115) and full statement (lines 73–75):
    `Papers.arxiv_2408_16781.center_exp_add_two_mul_le_of_chermakDelgadoMeasure_const`,
    `Papers.arxiv_2408_16781.center_exp_le_of_chermakDelgadoMeasure_const`,
    `Papers.arxiv_2408_16781.exists_isTHPGroup_and_exponents_le_of_chermakDelgadoMeasure_const`,
    `Papers.arxiv_2408_16781.isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const_thm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2408_16781

section MainTheorem

private lemma centralizer_zpowers_eq_top_of_mem_center {G : Type*} [Group G] {a : G}
    (ha : a ∈ Subgroup.center G) :
    Subgroup.centralizer (Subgroup.zpowers a : Set G) = ⊤ :=
  Subgroup.centralizer_eq_top_iff_subset.mpr (Subgroup.zpowers_le.mpr ha)

/-- If a nontrivial finite group $G$ has constant Chermak–Delgado measure on all nontrivial cyclic
subgroups, then $G$ is a $p$-group for $p = (\mathrm{Nat.card}\; G).\mathrm{minFac}$. -/
theorem isPGroup_minFac_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    IsPGroup (Nat.card G).minFac G := by
  let p : ℕ := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnot
  have hnot_sub : ¬ (Nat.card G).primeFactors ⊆ p.primeFactors := by
    rwa [← isPGroup_iff_primeFactors_card_subset hp.ne_zero]
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨q, hq_mem, hq_not⟩ := hnot_sub
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_mem
  have hqp : q ≠ p := by
    rintro rfl
    exact hq_not (Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hp_dvd : p ∣ Nat.card G := Nat.minFac_dvd (Nat.card G)
  have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  have hfac_pos : 0 < (Nat.card G).factorization p :=
    hp.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd
  have hP_lt : 1 < Nat.card P := by
    rw [hP_card]
    exact one_lt_pow₀ hp.one_lt hfac_pos.ne'
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP_lt
  obtain ⟨z, hz_center, hz_ord⟩ := P.isPGroup.exists_mem_center_orderOf_eq_prime
  have hz_ne : (z : G) ≠ 1 := by
    intro h1
    rw [← Subgroup.orderOf_coe, h1, orderOf_one] at hz_ord
    exact hp.ne_one hz_ord.symm
  let H₁ : Subgroup G := Subgroup.zpowers (z : G)
  have hH₁_mem : H₁ ∈ nontrivialCyclicSubgroups G :=
    zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hz_ne
  have hH₁_card : Nat.card H₁ = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord]
  have hP_le_cent : P.toSubgroup ≤ Subgroup.centralizer (H₁ : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hzg : (z : G) * g = g * (z : G) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hz_center ⟨g, hg⟩).symm
    exact (Commute.zpow_left hzg k).eq
  have hdvd_meas : p ^ ((Nat.card G).factorization p + 1) ∣ H₁.chermakDelgadoMeasure := by
    rw [pow_succ', ← hP_card, Subgroup.chermakDelgadoMeasure_def, hH₁_card]
    exact mul_dvd_mul_left p (Subgroup.card_dvd_of_le hP_le_cent)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨w, hw_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
  have hw_ne : w ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hw_ord
    exact hq.ne_one hw_ord.symm
  let H₂ : Subgroup G := Subgroup.zpowers w
  have hH₂_mem : H₂ ∈ nontrivialCyclicSubgroups G :=
    zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hw_ne
  have hH₂_card : Nat.card H₂ = q := by
    rw [Nat.card_zpowers, hw_ord]
  rw [hconst H₁ hH₁_mem H₂ hH₂_mem, Subgroup.chermakDelgadoMeasure_def, hH₂_card] at hdvd_meas
  have hcop : Nat.Coprime (p ^ ((Nat.card G).factorization p + 1)) q :=
    ((Nat.coprime_primes hp hq).mpr hqp.symm).pow_left _
  have hdvd_card : p ^ ((Nat.card G).factorization p + 1) ∣ Nat.card G :=
    (hcop.dvd_of_dvd_mul_left hdvd_meas).trans (Subgroup.card_subgroup_dvd_card _)
  exact Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp hdvd_card

/-- Every finite group $G$ whose nontrivial cyclic subgroups all have the same Chermak–Delgado
measure is a $p$-group for some prime $p$. -/
theorem exists_prime_isPGroup_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G]
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  rcases subsingleton_or_nontrivial G with _ | _
  · exact ⟨2, Nat.prime_two, IsPGroup.of_subsingleton 2 G⟩
  · exact ⟨(Nat.card G).minFac, Nat.minFac_prime (Finite.one_lt_card (α := G)).ne',
      isPGroup_minFac_of_chermakDelgadoMeasure_const hconst⟩

/-- If $G$ is a finite $p$-group (for prime $p$) whose nontrivial cyclic subgroups all have the
same Chermak–Delgado measure, then every element $a \in Z(G)$ satisfies $a^p = 1$. -/
theorem pow_prime_eq_one_of_mem_center_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)
    {a : G} (ha : a ∈ Subgroup.center G) :
    a ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hpow
  have ha_ne : a ≠ 1 := fun h1 ↦ hpow (by rw [h1, one_pow])
  have hmem_a : Subgroup.zpowers a ∈ nontrivialCyclicSubgroups G :=
    zpowers_mem_nontrivialCyclicSubgroups_iff.mpr ha_ne
  have hmem_ap : Subgroup.zpowers (a ^ p) ∈ nontrivialCyclicSubgroups G :=
    zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hpow
  have hmeas := hconst _ hmem_a _ hmem_ap
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_def,
    centralizer_zpowers_eq_top_of_mem_center ha,
    centralizer_zpowers_eq_top_of_mem_center ((Subgroup.center G).pow_mem ha p),
    Subgroup.card_top, Nat.card_zpowers, Nat.card_zpowers] at hmeas
  have hord_eq : orderOf a = orderOf (a ^ p) :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos hmeas
  have hpos : 0 < orderOf a := (hP.isOfFinOrder hp.ne_zero a).orderOf_pos
  have hdvd : p ∣ orderOf a := hP.dvd_orderOf ha_ne
  have hord_ap : orderOf (a ^ p) = orderOf a / p := by
    rw [orderOf_pow' a hp.ne_zero, Nat.gcd_eq_right hdvd]
  rw [hord_ap] at hord_eq
  exact (Nat.div_lt_self hpos hp.one_lt).ne hord_eq.symm

/-- If $G$ is a finite $p$-group (for prime $p$) whose nontrivial cyclic subgroups all have the
same Chermak–Delgado measure, then $Z(G) \le \Omega_1(G)$. -/
theorem center_le_ohm_one_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    Subgroup.center G ≤ (⊤ : Subgroup G).ohm p 1 := by
  intro a ha
  refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top a) ?_
  rw [pow_one]
  exact pow_prime_eq_one_of_mem_center_of_chermakDelgadoMeasure_const hp hP hconst ha

/-- In a nontrivial finite $p$-group $G$ (for prime $p$) whose nontrivial cyclic subgroups all
have the same Chermak–Delgado measure, the common value on $C(G)^*$ is
$p \cdot \mathrm{Nat.card}\; G$. -/
theorem chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)
    {H : Subgroup G} (hH : H ∈ nontrivialCyclicSubgroups G) :
    H.chermakDelgadoMeasure = p * Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz_center, hz_ord⟩ := hP.exists_mem_center_orderOf_eq_prime
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hz_ord
    exact hp.ne_one hz_ord.symm
  let Z₀ : Subgroup G := Subgroup.zpowers z
  have hZ₀_mem : Z₀ ∈ nontrivialCyclicSubgroups G :=
    zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hz_ne
  rw [hconst H hH Z₀ hZ₀_mem, Subgroup.chermakDelgadoMeasure_def,
    centralizer_zpowers_eq_top_of_mem_center hz_center, Subgroup.card_top, Nat.card_zpowers,
    hz_ord]

/-- A finite $p$-group $G$ (for prime $p$) whose nontrivial cyclic subgroups all have the same
Chermak–Delgado measure is a TH-$p$-group with $\Omega_1(G) = Z(G)$. -/
theorem isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    IsTHPGroup p G ∧ (⊤ : Subgroup G).ohm p 1 = Subgroup.center G := by
  have hcenter_le : Subgroup.center G ≤ (⊤ : Subgroup G).ohm p 1 :=
    center_le_ohm_one_of_chermakDelgadoMeasure_const hp hP hconst
  have hohm_le : (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G := by
    rcases subsingleton_or_nontrivial G with _ | _
    · intro x _
      rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _
    · rw [Subgroup.ohm_le_iff]
      intro x _ hpow
      rw [pow_one] at hpow
      by_cases hx1 : x = 1
      · exact hx1 ▸ Subgroup.one_mem _
      · by_contra hx_not
        let H : Subgroup G := Subgroup.zpowers x
        have hH_mem : H ∈ nontrivialCyclicSubgroups G :=
          zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hx1
        have hH_card : Nat.card H = p := by
          have : Fact p.Prime := ⟨hp⟩
          rw [Nat.card_zpowers, orderOf_eq_prime hpow hx1]
        have hcent_ne : Subgroup.centralizer (H : Set G) ≠ ⊤ := by
          intro htop
          rw [Subgroup.centralizer_eq_top_iff_subset] at htop
          exact hx_not (htop (Subgroup.mem_zpowers x))
        have hcent_lt : Nat.card ↥(Subgroup.centralizer (H : Set G)) < Nat.card G := by
          simpa only [Subgroup.card_top] using
            Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hcent_ne)
        have hmeas_lt : H.chermakDelgadoMeasure < p * Nat.card G := by
          rw [Subgroup.chermakDelgadoMeasure_def, hH_card]
          exact Nat.mul_lt_mul_of_pos_left hcent_lt hp.pos
        have hmeas_eq : H.chermakDelgadoMeasure = p * Nat.card G :=
          chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic hp hP hconst hH_mem
        exact hmeas_lt.ne hmeas_eq
  exact ⟨isTHPGroup_iff.mpr ⟨hp, hP, hohm_le⟩, le_antisymm hohm_le hcenter_le⟩

/-- Under constant Chermak–Delgado measure on $C(G)^*$ for a finite $p$-group $G$ of cardinality
$p^n$, exponent $p^m$, and center cardinality $p^k$, the exponents satisfy $k + 2m \le n + 2$. -/
theorem center_exp_add_two_mul_le_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] {p n m k : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)
    (hn : Nat.card G = p ^ n) (hm : Monoid.exponent G = p ^ m)
    (hk : Nat.card ↥(Subgroup.center G) = p ^ k) :
    k + 2 * m ≤ n + 2 := by
  rcases subsingleton_or_nontrivial G with hsub | _
  · have hG1 : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
    have hn0 : n = 0 := by
      have hp1 : p ^ n = p ^ 0 := by rw [← hn, hG1, pow_zero]
      exact Nat.pow_right_injective hp.two_le hp1
    have hm0 : m = 0 := by
      have hp1 : p ^ m = p ^ 0 := by rw [← hm, Monoid.exp_eq_one_of_subsingleton, pow_zero]
      exact Nat.pow_right_injective hp.two_le hp1
    have hk0 : k = 0 := by
      have hZ1 : Nat.card ↥(Subgroup.center G) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
      have hp1 : p ^ k = p ^ 0 := by rw [← hk, hZ1, pow_zero]
      exact Nat.pow_right_injective hp.two_le hp1
    omega
  · have : Fact p.Prime := ⟨hp⟩
    have : Group.IsNilpotent G := hP.isNilpotent
    obtain ⟨b, hb⟩ := Group.exists_orderOf_eq_exponent_of_finite_of_isNilpotent G
    have hb_ord : orderOf b = p ^ m := hb.trans hm
    have hb_ne : b ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hb
      exact (Monoid.one_lt_exponent (G := G)).ne hb
    let B : Subgroup G := Subgroup.zpowers b
    let Z : Subgroup G := Subgroup.center G
    have hB_mem : B ∈ nontrivialCyclicSubgroups G :=
      zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hb_ne
    have hB_card : Nat.card B = p ^ m := by
      rw [Nat.card_zpowers, hb_ord]
    have hB_meas : B.chermakDelgadoMeasure = p * p ^ n := by
      rw [chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic hp hP hconst hB_mem,
        hn]
    have hBZ_sub : (B : Set G) * (Z : Set G) ⊆ (Subgroup.centralizer (B : Set G) : Set G) := by
      refine Subgroup.mul_subset ?_ (Subgroup.center_le_centralizer (B : Set G))
      intro x hx y hy
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ((Commute.refl b).zpow_zpow j i).eq
    have hBZ_ncard : ((B : Set G) * (Z : Set G)).ncard ≤
        Nat.card ↥(Subgroup.centralizer (B : Set G)) := by
      have hcard_cent : Nat.card ↥(Subgroup.centralizer (B : Set G)) =
          ((Subgroup.centralizer (B : Set G) : Set G)).ncard :=
        (Nat.card_coe_set_eq (Subgroup.centralizer (B : Set G) : Set G)).symm
      rw [hcard_cent]
      exact Set.ncard_le_ncard hBZ_sub (Set.toFinite _)
    have hinf_le : Nat.card ↥(B ⊓ Z) ≤ p := by
      have : IsCyclic ↥(B ⊓ Z) := Subgroup.isCyclic_of_le (inf_le_left : B ⊓ Z ≤ B)
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥(B ⊓ Z))
      have hg_ord : orderOf g = Nat.card ↥(B ⊓ Z) := orderOf_eq_card_of_forall_mem_zpowers hg
      have hg_pow : g ^ p = 1 := Subtype.ext <| by
        rw [Subgroup.coe_pow, OneMemClass.coe_one]
        exact pow_prime_eq_one_of_mem_center_of_chermakDelgadoMeasure_const hp hP hconst g.2.2
      exact Nat.le_of_dvd hp.pos (hg_ord ▸ orderOf_dvd_of_pow_eq_one hg_pow)
    have hmul_le : Nat.card B * Nat.card Z ≤
        Nat.card ↥(Subgroup.centralizer (B : Set G)) * p := by
      rw [← Subgroup.ncard_mul_mul_card_inf B Z]
      exact Nat.mul_le_mul hBZ_ncard hinf_le
    have hpow_le : p ^ (2 * m + k) ≤ p ^ (n + 2) := by
      calc p ^ (2 * m + k)
          = p ^ m * (p ^ m * p ^ k) := by rw [two_mul, add_assoc, pow_add, pow_add]
        _ = Nat.card B * (Nat.card B * Nat.card Z) := by rw [hB_card, hk]
        _ ≤ Nat.card B * (Nat.card ↥(Subgroup.centralizer (B : Set G)) * p) :=
            Nat.mul_le_mul_left _ hmul_le
        _ = B.chermakDelgadoMeasure * p := by
            rw [Subgroup.chermakDelgadoMeasure_def, mul_assoc]
        _ = (p * p ^ n) * p := by rw [hB_meas]
        _ = p ^ (n + 2) := by ring
    have hle : 2 * m + k ≤ n + 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
    omega

/-- Under constant Chermak–Delgado measure on $C(G)^*$ for a finite $p$-group $G$ of cardinality
$p^n$, exponent $p^m$, and center cardinality $p^k$, the exponents satisfy
$(k : \mathbb{Z}) \le (n : \mathbb{Z}) - 2(m : \mathbb{Z}) + 2$. -/
theorem center_exp_le_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] {p n m k : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)
    (hn : Nat.card G = p ^ n) (hm : Monoid.exponent G = p ^ m)
    (hk : Nat.card ↥(Subgroup.center G) = p ^ k) :
    (k : ℤ) ≤ (n : ℤ) - 2 * (m : ℤ) + 2 := by
  have hnat := center_exp_add_two_mul_le_of_chermakDelgadoMeasure_const hp hP hconst hn hm hk
  omega

/-- For every finite group $G$ whose nontrivial cyclic subgroups all have the same Chermak–Delgado
measure, there exist a prime $p$ and exponents $n, m, k \in \mathbb{N}$ such that $G$ is a
TH-$p$-group with $\Omega_1(G) = Z(G)$, $\mathrm{Nat.card}\; G = p^n$,
$\mathrm{Monoid.exponent}\; G = p^m$, $\mathrm{Nat.card}\; Z(G) = p^k$, and
$(k : \mathbb{Z}) \le (n : \mathbb{Z}) - 2(m : \mathbb{Z}) + 2$. -/
theorem exists_isTHPGroup_and_exponents_le_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G]
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    ∃ p : ℕ, IsTHPGroup p G ∧ (⊤ : Subgroup G).ohm p 1 = Subgroup.center G ∧
      ∃ n m k : ℕ, Nat.card G = p ^ n ∧ Monoid.exponent G = p ^ m ∧
        Nat.card ↥(Subgroup.center G) = p ^ k ∧ (k : ℤ) ≤ (n : ℤ) - 2 * (m : ℤ) + 2 := by
  obtain ⟨p, hp, hP⟩ := exists_prime_isPGroup_of_chermakDelgadoMeasure_const hconst
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hTH, hohm⟩ := isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const hp hP hconst
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  obtain ⟨m, hm⟩ := isPGroup_iff_exponent_eq_pow.mp hP
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (Subgroup.center G))
  exact ⟨p, hTH, hohm, n, m, k, hn, hm, hk,
    center_exp_le_of_chermakDelgadoMeasure_const hp hP hconst hn hm hk⟩

/-- Every finite group $G$ whose nontrivial cyclic subgroups all have the same Chermak–Delgado
measure is a TH-$p$-group (for some prime $p$) with $\Omega_1(G) = Z(G)$, and whenever
$\mathrm{Nat.card}\; G = p^n$, $\mathrm{Monoid.exponent}\; G = p^m$, and
$\mathrm{Nat.card}\; Z(G) = p^k$, one has
$(k : \mathbb{Z}) \le (n : \mathbb{Z}) - 2(m : \mathbb{Z}) + 2$. -/
theorem isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const_thm
    {G : Type*} [Group G] [Finite G]
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    ∃ p : ℕ, IsTHPGroup p G ∧ (⊤ : Subgroup G).ohm p 1 = Subgroup.center G ∧
      ∀ n m k : ℕ, Nat.card G = p ^ n → Monoid.exponent G = p ^ m →
        Nat.card ↥(Subgroup.center G) = p ^ k → (k : ℤ) ≤ (n : ℤ) - 2 * (m : ℤ) + 2 := by
  obtain ⟨p, hp, hP⟩ := exists_prime_isPGroup_of_chermakDelgadoMeasure_const hconst
  obtain ⟨hTH, hohm⟩ := isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const hp hP hconst
  exact ⟨p, hTH, hohm, fun n m k hn hm hk ↦
    center_exp_le_of_chermakDelgadoMeasure_const hp hP hconst hn hm hk⟩

end MainTheorem

end Papers.arxiv_2408_16781
