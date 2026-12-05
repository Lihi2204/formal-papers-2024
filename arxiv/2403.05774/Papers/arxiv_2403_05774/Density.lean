module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On CLT and non-CLT
   groups", arXiv:2403.05774, https://arxiv.org/abs/2403.05774, DOI:
   https://doi.org/10.1007/s10231-024-01450-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.CLT
public import PaperLib.GroupTheory.Subgroup.IsoConjClasses
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.NatDivisors
public import Papers.arxiv_2403_05774.Defs
public import Papers.arxiv_2403_05774.SemidirectFamily

import Mathlib.Algebra.Group.ULift
import Papers.arxiv_2403_05774.SubsumDensity

/-!
# CLT-Degree Density in `[0, 1]`, Corollaries 1.3–1.4, and Symmetric-Group Inequalities

This module formalizes Theorem 1.2, Corollaries 1.3 and 1.4, and the Section 1 Open Problem and
$S_n$ subgroup-class inequalities from Marius Tărnăuceanu, *On CLT and non-CLT groups*
(`arXiv:2403.05774`), proved unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:
* `closure_range_cltDegree`: density of all finite-group CLT degrees in $[0, 1]$ across any
  universe `Type u` (Theorem 1.2).
* `not_exists_pos_lt_cltDegree`, `not_exists_pos_lt_subgroupOrderCount_div`: absence of a
  positive lower bound $c > 0$ on $d_{\mathrm{CLT}}(G) = D(G) / \tau(|G|)$ (Corollary 1.3).
* `tendsto_cltDegree_denseSemidirect`, `denseSemidirectGroup_two_three_witness`,
  `not_exists_lt_one_cltDegree_le_of_not_isCLT`: absence of an upper bound $c < 1$ on
  $d_{\mathrm{CLT}}(G)$ over finite non-CLT groups, witnessed by $(G_{2,3}^n)_{n \ge 0}$
  (Corollary 1.4).
* `SymmetricGroupCLTDegreeTendstoZero`, `symmetricGroupCLTDegreeTendstoZero_def`,
  `symmetricGroupCLTDegreeTendstoZero_iff`, `cltDegree_perm_le_natCard_isoClasses_div`,
  `natCard_isoClasses_perm_div_le_orbitType_div`,
  `symmetricGroupCLTDegreeTendstoZero_of_isoClasses_tendsto_zero`,
  `symmetricGroupCLTDegreeTendstoZero_of_orbitType_tendsto_zero`,
  `perm_fin_three_cltDegree_iso_orbitType_eq_one`: Section 1 Open Problem, unconditional
  inequalities
  $d_{\mathrm{CLT}}(S_n) \le \#\mathrm{iso}(S_n)/\tau(n!) \le \#\mathrm{ccs}(S_n)/\tau(n!)$,
  conditional limit reductions, and the $n = 3$ equality witness.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Sections 1 & 3; note `main.tex`
  has no `\label` anchors):
  * Theorem 1.2 (lines 93--98, 207--240): `closure_range_cltDegree`.
  * Corollary 1.3 (lines 102--104): `not_exists_pos_lt_cltDegree`,
    `not_exists_pos_lt_subgroupOrderCount_div`.
  * Corollary 1.4 and Section 3 witness family (lines 108--110, 243):
    `tendsto_cltDegree_denseSemidirect`, `denseSemidirectGroup_two_three_witness`,
    `not_exists_lt_one_cltDegree_le_of_not_isCLT`.
  * Open problem and $S_n$ inequalities (lines 115--121): `SymmetricGroupCLTDegreeTendstoZero`,
    `symmetricGroupCLTDegreeTendstoZero_def`, `symmetricGroupCLTDegreeTendstoZero_iff`,
    `cltDegree_perm_le_natCard_isoClasses_div`,
    `natCard_isoClasses_perm_div_le_orbitType_div`,
    `symmetricGroupCLTDegreeTendstoZero_of_isoClasses_tendsto_zero`,
    `symmetricGroupCLTDegreeTendstoZero_of_orbitType_tendsto_zero`,
    `perm_fin_three_cltDegree_iso_orbitType_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

open Group

/-! ### 1. Density of CLT Degrees in `[0, 1]` (Theorem 1.2) -/

private lemma closure_range_cltDegree_type0 :
    closure {r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G), r = cltDegree G} =
      Set.Icc (0 : ℝ) 1 := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro r ⟨G, _, _, rfl⟩
    exact cltDegree_mem_Icc G
  · rw [← closure_finset_prod_three_mul_add_five_div_eq_Icc]
    refine closure_mono ?_
    rintro r ⟨I, rfl⟩
    let k := I.card
    let e : Fin k ≃ I := (Finset.equivFin I).symm
    obtain ⟨p, q, hpq_spec, hpq_disj⟩ := exists_pairwise_disjoint_prime_pairs_dvd_succ k
    let G : Fin k → Type := fun i ↦
      DenseSemidirectGroup (hpq_spec i).1 (hpq_spec i).2.1 (hpq_spec i).2.2.2 (e i).1
    have : ∀ i : Fin k, Finite (G i) := fun i ↦
      finite_denseSemidirectGroup (hpq_spec i).1 (hpq_spec i).2.1 (hpq_spec i).2.2.2 (e i).1
    have hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)) := by
      intro i j hij
      have hdisj : Disjoint ({p i, q i} : Finset ℕ) {p j, q j} := hpq_disj hij
      rw [Finset.disjoint_left] at hdisj
      have hpi_ne_pj : p i ≠ p j := fun h ↦
        hdisj (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_self _ _)
      have hpi_ne_qj : p i ≠ q j := fun h ↦
        hdisj (Finset.mem_insert_self _ _)
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hqi_ne_pj : q i ≠ p j := fun h ↦
        hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by rw [h]; exact Finset.mem_insert_self _ _)
      have hqi_ne_qj : q i ≠ q j := fun h ↦
        hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hpi := (hpq_spec i).1
      have hqi := (hpq_spec i).2.1
      have hpj := (hpq_spec j).1
      have hqj := (hpq_spec j).2.1
      rw [natCard_denseSemidirectGroup, natCard_denseSemidirectGroup]
      refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.mul_right ?_ ?_
        · exact ((Nat.coprime_primes hpi hpj).mpr hpi_ne_pj).pow _ _
        · exact ((Nat.coprime_primes hpi hqj).mpr hpi_ne_qj).pow _ _
      · refine Nat.Coprime.mul_right ?_ ?_
        · exact ((Nat.coprime_primes hqi hpj).mpr hqi_ne_pj).pow _ _
        · exact ((Nat.coprime_primes hqi hqj).mpr hqi_ne_qj).pow _ _
    refine ⟨∀ i : Fin k, G i, inferInstance, inferInstance, ?_⟩
    rw [cltDegree_pi_of_pairwise_coprime G hcop]
    have hprod_eq : (∏ i : Fin k, cltDegree (G i)) =
        ∏ i : Fin k, (((3 * (e i).1 + 5 : ℕ) : ℝ) / ((3 * (e i).1 + 6 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [cltDegree_denseSemidirectGroup (hpq_spec i).1 (hpq_spec i).2.1
        (hpq_spec i).2.2.1 (hpq_spec i).2.2.2 (e i).1]
      push_cast
      rfl
    rw [hprod_eq, Fintype.prod_equiv e _ (fun x : I ↦
      (((3 * x.1 + 5 : ℕ) : ℝ) / ((3 * x.1 + 6 : ℕ) : ℝ))) fun _ ↦ rfl]
    exact (Finset.prod_coe_sort I fun n ↦
      (((3 * n + 5 : ℕ) : ℝ) / ((3 * n + 6 : ℕ) : ℝ))).symm

/-- **Theorem 1.2**: in every universe `Type u`, the set of CLT degrees of finite groups is
dense in `[0, 1]`. -/
theorem closure_range_cltDegree.{u} :
    closure {r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G), r = cltDegree G} =
      Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro r ⟨G, _, _, rfl⟩
    exact cltDegree_mem_Icc G
  · rw [← closure_range_cltDegree_type0]
    refine closure_mono ?_
    rintro r ⟨G, _, _, rfl⟩
    have : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
    exact ⟨ULift.{u} G, inferInstance, inferInstance,
      (cltDegree_congr (MulEquiv.ulift (α := G))).symm⟩

/-! ### 2. Corollaries 1.3 and 1.4 -/

/-- **Corollary 1.3**: there is no constant $c > 0$ strictly bounding $d_{\mathrm{CLT}}(G)$ from
below over all finite groups $G$ in `Type u`. -/
theorem not_exists_pos_lt_cltDegree.{u} :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (G : Type u) [Group G] [Finite G], c < cltDegree G := by
  rintro ⟨c, hc_pos, hc_bound⟩
  have h0_mem : (0 : ℝ) ∈
      closure {r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G), r = cltDegree G} := by
    rw [closure_range_cltDegree.{u}]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨r, ⟨G, _, _, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp h0_mem c hc_pos
  have hpos : 0 < cltDegree G := cltDegree_pos G
  have hlt : cltDegree G < c := by simpa [Real.dist_eq, abs_of_pos hpos] using hdist
  exact absurd (hc_bound G) (not_lt_of_ge hlt.le)

/-- Divisor-ratio form of Corollary 1.3: there is no constant $c > 0$ such that
$D(G) / \tau(|G|) > c$ for every finite group $G$ in `Type u`. -/
theorem not_exists_pos_lt_subgroupOrderCount_div.{u} :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (G : Type u) [Group G] [Finite G],
        c < (subgroupOrderCount G : ℝ) / ((Nat.card G).divisors.card : ℝ) := by
  simp_rw [← cltDegree_def]
  exact not_exists_pos_lt_cltDegree.{u}

/-- For fixed primes $p, q$ with $q$ odd and $q \mid p + 1$, the CLT degrees of the non-CLT family
`DenseSemidirectGroup` converge to $1$ as $n \to \infty$. -/
theorem tendsto_cltDegree_denseSemidirect {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_odd : Odd q) (hdvd : q ∣ p + 1) :
    Filter.Tendsto (fun n : ℕ ↦ cltDegree (DenseSemidirectGroup hp hq hdvd n))
      Filter.atTop (nhds 1) := by
  refine tendsto_three_mul_add_five_div.congr fun n ↦ ?_
  rw [cltDegree_denseSemidirectGroup hp hq hq_odd hdvd n]
  push_cast
  rfl

/-- Concrete non-CLT witness sequence $(G_{2,3}^n)_{n \ge 0} = ((C_2^2 \rtimes C_3) \times C_3^n)$
whose CLT degrees converge to $1$. -/
theorem denseSemidirectGroup_two_three_witness :
    (∀ n : ℕ,
      Finite (DenseSemidirectGroup Nat.prime_two Nat.prime_three (by decide : 3 ∣ 2 + 1) n) ∧
      ¬ IsCLT (DenseSemidirectGroup Nat.prime_two Nat.prime_three (by decide : 3 ∣ 2 + 1) n)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        cltDegree (DenseSemidirectGroup Nat.prime_two Nat.prime_three (by decide : 3 ∣ 2 + 1) n))
      Filter.atTop (nhds 1) :=
  ⟨fun n ↦ ⟨finite_denseSemidirectGroup Nat.prime_two Nat.prime_three (by decide) n,
      not_isCLT_denseSemidirectGroup Nat.prime_two Nat.prime_three (by decide) (by decide) n⟩,
    tendsto_cltDegree_denseSemidirect Nat.prime_two Nat.prime_three (by decide) (by decide)⟩

private lemma not_exists_lt_one_cltDegree_le_of_not_isCLT_type0 :
    ¬ ∃ c : ℝ, c < 1 ∧ ∀ (G : Type) [Group G] [Finite G], ¬ IsCLT G → cltDegree G ≤ c := by
  rintro ⟨c, hc_lt, hc_bound⟩
  obtain ⟨hwit, hlim⟩ := denseSemidirectGroup_two_three_witness
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hlim (Ioi_mem_nhds hc_lt))
  have : Finite (DenseSemidirectGroup Nat.prime_two Nat.prime_three (by decide : 3 ∣ 2 + 1) n) :=
    (hwit n).1
  exact absurd (hc_bound _ (hwit n).2) (not_le_of_gt (hn n le_rfl))

/-- **Corollary 1.4**: there is no constant $c < 1$ bounding $d_{\mathrm{CLT}}(G) \le c$ over all
finite non-CLT groups $G$ in `Type u`. -/
theorem not_exists_lt_one_cltDegree_le_of_not_isCLT.{u} :
    ¬ ∃ c : ℝ, c < 1 ∧ ∀ (G : Type u) [Group G] [Finite G], ¬ IsCLT G → cltDegree G ≤ c := by
  rintro ⟨c, hc_lt, hc_bound⟩
  refine not_exists_lt_one_cltDegree_le_of_not_isCLT_type0 ⟨c, hc_lt, fun G _ _ hG ↦ ?_⟩
  have : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
  have hnonclt : ¬ IsCLT (ULift.{u} G) := fun hU ↦
    hG ((MulEquiv.ulift (α := G)).isCLT_iff.mp hU)
  rw [← cltDegree_congr (MulEquiv.ulift (α := G))]
  exact hc_bound (ULift.{u} G) hnonclt

/-! ### 3. Section 1 Open Problem and Symmetric-Group Inequalities -/

/-- Open problem from Section 1: whether $\lim_{n \to \infty} d_{\mathrm{CLT}}(S_n) = 0$. -/
def SymmetricGroupCLTDegreeTendstoZero : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ cltDegree (Equiv.Perm (Fin n))) Filter.atTop (nhds 0)

/-- Definitional expansion of `SymmetricGroupCLTDegreeTendstoZero`. -/
theorem symmetricGroupCLTDegreeTendstoZero_def :
    SymmetricGroupCLTDegreeTendstoZero =
      Filter.Tendsto (fun n : ℕ ↦ cltDegree (Equiv.Perm (Fin n))) Filter.atTop (nhds 0) := by
  rfl

/-- Logical characterization of `SymmetricGroupCLTDegreeTendstoZero`. -/
@[simp, grind =]
theorem symmetricGroupCLTDegreeTendstoZero_iff :
    SymmetricGroupCLTDegreeTendstoZero ↔
      Filter.Tendsto (fun n : ℕ ↦ cltDegree (Equiv.Perm (Fin n))) Filter.atTop (nhds 0) :=
  Iff.rfl

private lemma natCard_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- First symmetric-group CLT inequality:
$d_{\mathrm{CLT}}(S_n) \le \frac{\#\mathrm{iso}(S_n)}{\tau(n!)}$. -/
theorem cltDegree_perm_le_natCard_isoClasses_div (n : ℕ) :
    cltDegree (Equiv.Perm (Fin n)) ≤
      (Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin n))) : ℝ) /
        ((n.factorial).divisors.card : ℝ) := by
  rw [cltDegree_def, natCard_perm_fin]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (subgroupOrderCount_le_natCard_isoClasses (Equiv.Perm (Fin n))))
    (Nat.cast_nonneg _)

/-- Second symmetric-group CLT inequality:
$\frac{\#\mathrm{iso}(S_n)}{\tau(n!)} \le \frac{\#\mathrm{ccs}(S_n)}{\tau(n!)}$. -/
theorem natCard_isoClasses_perm_div_le_orbitType_div (n : ℕ) :
    (Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin n))) : ℝ) /
        ((n.factorial).divisors.card : ℝ) ≤
      (Nat.card (OrbitType (Equiv.Perm (Fin n))) : ℝ) /
        ((n.factorial).divisors.card : ℝ) :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Subgroup.natCard_isoClasses_le_natCard_orbitType (G := Equiv.Perm (Fin n))))
    (Nat.cast_nonneg _)

/-- If $\#\mathrm{iso}(S_n) / \tau(n!) \to 0$ as $n \to \infty$, then
$d_{\mathrm{CLT}}(S_n) \to 0$. -/
theorem symmetricGroupCLTDegreeTendstoZero_of_isoClasses_tendsto_zero
    (hiso :
      Filter.Tendsto
        (fun n : ℕ ↦
          (Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin n))) : ℝ) /
            ((n.factorial).divisors.card : ℝ))
        Filter.atTop (nhds 0)) :
    SymmetricGroupCLTDegreeTendstoZero :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hiso
    (fun n ↦ (cltDegree_pos (Equiv.Perm (Fin n))).le)
    cltDegree_perm_le_natCard_isoClasses_div

/-- If $\#\mathrm{ccs}(S_n) / \tau(n!) \to 0$ as $n \to \infty$, then
$d_{\mathrm{CLT}}(S_n) \to 0$. -/
theorem symmetricGroupCLTDegreeTendstoZero_of_orbitType_tendsto_zero
    (hconj :
      Filter.Tendsto
        (fun n : ℕ ↦
          (Nat.card (OrbitType (Equiv.Perm (Fin n))) : ℝ) /
            ((n.factorial).divisors.card : ℝ))
        Filter.atTop (nhds 0)) :
    SymmetricGroupCLTDegreeTendstoZero :=
  symmetricGroupCLTDegreeTendstoZero_of_isoClasses_tendsto_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconj
      (fun _ ↦ by positivity) natCard_isoClasses_perm_div_le_orbitType_div)

private lemma pow_natCard_eq_one_perm {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma orderOf_eq_prime_of_ne_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {x : G} (hx : x ^ p = 1) (hx1 : x ≠ 1) : orderOf x = p :=
  (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx)).resolve_left
    fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)

private lemma natCard_orbitType_perm_fin_three_le :
    Nat.card (OrbitType (Equiv.Perm (Fin 3))) ≤ 4 := by
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let γ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [natCard_perm_fin]; decide
  have hmem_s3 : ∀ x : Equiv.Perm (Fin 3),
      x = 1 ∨ x = σ₀ ∨ x = σ₁ ∨ x = σ₂ ∨ x = γ ∨ x = γ⁻¹ := by decide
  have hconj_eq : ∀ {a b g : Equiv.Perm (Fin 3)}, MulAut.conj g a = b →
      OrbitType.mk (Subgroup.zpowers a) = OrbitType.mk (Subgroup.zpowers b) := by
    intro a b g hab
    refine OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr ⟨g, ?_⟩)
    change (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers b
    rw [MonoidHom.map_zpowers, ← hab]
    rfl
  let f : Fin 4 → OrbitType (Equiv.Perm (Fin 3)) := fun i ↦
    match i with
    | 0 => OrbitType.mk ⊥
    | 1 => OrbitType.mk (Subgroup.zpowers σ₀)
    | 2 => OrbitType.mk (Subgroup.zpowers γ)
    | 3 => OrbitType.mk ⊤
  have hf_surj : Function.Surjective f := by
    intro c
    obtain ⟨H, rfl⟩ := OrbitType.mk_surjective c
    have hdvd : Nat.card H ∣ 6 := hcardS3 ▸ Subgroup.card_subgroup_dvd_card H
    have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
      have hmem : Nat.card H ∈ (6 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
      have h6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
      rw [h6] at hmem
      simpa using hmem
    rcases hcases with h1 | h2 | h3 | h6
    · refine ⟨0, congrArg OrbitType.mk ?_⟩
      have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact ((Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦
        Subtype.ext_iff.mp (Subsingleton.elim ⟨x, hx⟩ (1 : H))).symm
    · have hnt : Nontrivial H := by rw [← Finite.one_lt_card_iff_nontrivial]; omega
      obtain ⟨⟨x, hxH⟩, hx1⟩ := exists_ne (1 : H)
      have hx_ne : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
      have hx_sq : x ^ 2 = 1 := by
        have hpow : (⟨x, hxH⟩ : H) ^ Nat.card H = 1 := pow_natCard_eq_one_perm _
        rw [h2] at hpow
        exact congrArg Subtype.val hpow
      have hswap : x = σ₀ ∨ x = σ₁ ∨ x = σ₂ := by
        rcases hmem_s3 x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hx_ne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hx_sq (by decide)
        · exact absurd hx_sq (by decide)
      have hH_eq : H = Subgroup.zpowers x := by
        have hle : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.mpr hxH
        have hord : Nat.card (Subgroup.zpowers x) = 2 := by
          rw [Nat.card_zpowers]; exact orderOf_eq_prime_of_ne_one Nat.prime_two hx_sq hx_ne
        exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
      refine ⟨1, ?_⟩
      rw [hH_eq]
      rcases hswap with rfl | rfl | rfl
      · rfl
      · exact (hconj_eq (by decide : MulAut.conj σ₂ σ₁ = σ₀)).symm
      · exact (hconj_eq (by decide : MulAut.conj σ₁ σ₂ = σ₀)).symm
    · have hnt : Nontrivial H := by rw [← Finite.one_lt_card_iff_nontrivial]; omega
      obtain ⟨⟨x, hxH⟩, hx1⟩ := exists_ne (1 : H)
      have hx_ne : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
      have hx_cube : x ^ 3 = 1 := by
        have hpow : (⟨x, hxH⟩ : H) ^ Nat.card H = 1 := pow_natCard_eq_one_perm _
        rw [h3] at hpow
        exact congrArg Subtype.val hpow
      have hγ_mem : γ ∈ H := by
        rcases hmem_s3 x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hx_ne
        · exact absurd hx_cube (by decide)
        · exact absurd hx_cube (by decide)
        · exact absurd hx_cube (by decide)
        · exact hxH
        · simpa using H.inv_mem hxH
      have hle : Subgroup.zpowers γ ≤ H := Subgroup.zpowers_le.mpr hγ_mem
      have hord : Nat.card (Subgroup.zpowers γ) = 3 := by
        rw [Nat.card_zpowers]
        exact orderOf_eq_prime_of_ne_one Nat.prime_three (by decide) (by decide)
      have hH_eq : H = Subgroup.zpowers γ :=
        (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
      exact ⟨2, congrArg OrbitType.mk hH_eq.symm⟩
    · refine ⟨3, congrArg OrbitType.mk ?_⟩
      exact (Subgroup.eq_top_of_card_eq H (by rw [h6, hcardS3])).symm
  calc
    Nat.card (OrbitType (Equiv.Perm (Fin 3))) ≤ Nat.card (Fin 4) :=
      Nat.card_le_card_of_surjective f hf_surj
    _ = 4 := Nat.card_fin 4

/-- Concrete $n = 3$ (`Fin 3`) equality witness for the symmetric-group CLT inequalities:
$d_{\mathrm{CLT}}(S_3) = \#\mathrm{iso}(S_3) / \tau(3!) = \#\mathrm{ccs}(S_3) / \tau(3!) = 1$. -/
theorem perm_fin_three_cltDegree_iso_orbitType_eq_one :
    cltDegree (Equiv.Perm (Fin 3)) = 1 ∧
      (Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin 3))) : ℝ) /
          (((3 : ℕ).factorial).divisors.card : ℝ) = 1 ∧
      (Nat.card (OrbitType (Equiv.Perm (Fin 3))) : ℝ) /
          (((3 : ℕ).factorial).divisors.card : ℝ) = 1 := by
  have h1 : 4 ≤ Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin 3))) := by
    rw [← subgroupOrderCount_perm_fin_three]
    exact subgroupOrderCount_le_natCard_isoClasses (Equiv.Perm (Fin 3))
  have h2 : Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin 3))) ≤
      Nat.card (OrbitType (Equiv.Perm (Fin 3))) :=
    Subgroup.natCard_isoClasses_le_natCard_orbitType
  have h3 : Nat.card (OrbitType (Equiv.Perm (Fin 3))) ≤ 4 :=
    natCard_orbitType_perm_fin_three_le
  have hiso : Nat.card (Subgroup.IsoClasses (Equiv.Perm (Fin 3))) = 4 := by omega
  have hconj : Nat.card (OrbitType (Equiv.Perm (Fin 3))) = 4 := by omega
  have hdiv_nat : ((3 : ℕ).factorial).divisors.card = 4 := by decide
  refine ⟨cltDegree_perm_fin_three, ?_, ?_⟩
  · rw [hiso, hdiv_nat]; norm_num
  · rw [hconj, hdiv_nat]; norm_num

end Papers.arxiv_2403_05774
