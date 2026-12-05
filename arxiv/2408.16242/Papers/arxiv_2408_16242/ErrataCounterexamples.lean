module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2408_16242.CentralQuotient

import PaperLib.RepresentationTheory.CharacterTable.HaradaNumber

/-!
# Counterexamples to Source Discrepancies in `arXiv:2408.16242v1`

This module provides compiling, genuine-carrier counterexamples for the compiled discrepancies in
Toshiyuki Abe's `arXiv:2408.16242v1`:

1. **Theorem 3.8 (`\label{thm4-12}`, `\label{gram3-20}`, line 974)**: the paper states the exponent
   of $\kappa_N(G)$ as $|Z / N|$ instead of $|\{\phi \in \mathrm{Irr}(Z) \mid \ker \phi = N\}|$.
   We disprove the stated formula on $G = D_8 \times C_2$ with central subgroup
   $Z = Z(D_8) \times C_2 \le Z(G)$, where $\kappa_{Z_1}(G) > 1$ for $Z_1 = Z(D_8) \times \{1\}$
   and $|\{\phi \in \mathrm{Irr}(Z) \mid \ker \phi = Z_1\}| = 1 < 2 = |Z / Z_1|$, making the
   paper's right-hand side strictly larger than $h(G)^2$.
2. **Proof of Proposition 4.5 (`\label{prop-Mp}`, line 1757)**: for arbitrary prime $p$ and
   $d > 2$, the proof asserts that $Z = G' = \langle x^{p^{d-2}} \rangle$ is of order $2$ (a typo
   for order $p$). On $M(3^3)$ (`ModularMaximalCyclicGroup 3 0`), $|G'| = 3 \ne 2$.
3. **Proposition 4.6 (`\label{propsd}`, line 1770)**: the paper states $n \ge 2$ instead of
   $n \ge 4$ (the range used in the presentation on line 1767). At $n = 3$, the presentation
   $\langle \sigma, \tau \mid \sigma^4 = \tau^2 = 1,\, \sigma^\tau = \sigma^{2-1} = \sigma \rangle$
   yields the abelian group $C_4 \times C_2$ (realized as `SplitMetacyclicGroup 4 2 1 ...`), for
   which $h(G) = 1 \ne 4 = 2^{2(3-2)}$ and $|G'| = 1 \ne 2$.

## Main declarations

* `Papers.«arxiv-2408.16242».erratum_thm3_8_counterexample`: strict inequality disproving
  equation `(3.10)` / `\label{gram3-20}` as written on `CounterG` and `counterZ`.
* `Papers.«arxiv-2408.16242».erratum_prop4_5_proof_order_counterexample`: disproof of the line 1757
  proof claim $|G'| = 2$ on `ModularMaximalCyclicGroup 3 0`.
* `Papers.«arxiv-2408.16242».erratum_prop4_6_n3_counterexample`: disproof of Proposition 4.6's
  `n ≥ 2` range at `n = 3` using `SD8PresentationGroup`.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 3.3, Theorem 3.8 (`\label{thm4-12}`, `\label{gram3-20}`, lines 970–976).
  * Section 4.4, Proposition 4.5 proof (`\label{prop-Mp}`, line 1757).
  * Section 4.4, Proposition 4.6 (`\label{propsd}`, lines 1762–1771).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators

section ErratumTheorem38

/-- Counterexample group $G = D_8 \times C_2$ for Theorem 3.8 as stated. -/
abbrev CounterG : Type := DihedralGroup 4 × Multiplicative (ZMod 2)

/-- Central subgroup $Z = Z(D_8) \times C_2 \le Z(D_8 \times C_2)$ for the Theorem 3.8
counterexample. -/
def counterZ : Subgroup CounterG :=
  (Subgroup.center (DihedralGroup 4)).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))

/-- `counterZ` is contained in the center of `CounterG`. -/
theorem counterZ_le_center : counterZ ≤ Subgroup.center CounterG := by
  rintro ⟨a, b⟩ ⟨ha, _⟩
  rw [Subgroup.mem_center_iff]
  rintro ⟨x, y⟩
  exact Prod.ext (Subgroup.mem_center_iff.mp ha x) (mul_comm y b)

/-- `counterZ` is normal in `CounterG`. -/
scoped instance counterZ_normal : counterZ.Normal :=
  Subgroup.normal_of_le_center counterZ_le_center

private def counterZ1 : Subgroup CounterG :=
  (Subgroup.center (DihedralGroup 4)).prod (⊥ : Subgroup (Multiplicative (ZMod 2)))

private theorem counterZ1_le_counterZ : counterZ1 ≤ counterZ := by
  rintro ⟨a, b⟩ ⟨ha, _⟩
  exact ⟨ha, trivial⟩

private theorem mem_center_D8_iff (g : DihedralGroup 4) :
    g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = DihedralGroup.r 2 := by
  constructor
  · intro hg
    have hcomm_r := Subgroup.mem_center_iff.mp hg (DihedralGroup.r 1)
    have hcomm_sr := Subgroup.mem_center_iff.mp hg (DihedralGroup.sr 0)
    cases g with
    | r i =>
      fin_cases i
      · exact Or.inl rfl
      · exfalso; exact absurd hcomm_sr (by decide)
      · exact Or.inr rfl
      · exfalso; exact absurd hcomm_sr (by decide)
    | sr i =>
      fin_cases i <;> exfalso <;> exact absurd hcomm_r (by decide)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro x
      cases x with
      | r i => fin_cases i <;> decide
      | sr i => fin_cases i <;> decide

private theorem card_center_D8 : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
  classical
  let _ : Fintype (Subgroup.center (DihedralGroup 4)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hcard : (Finset.univ.filter (· ∈ Subgroup.center (DihedralGroup 4))).card = 2 := by
    have heq : Finset.univ.filter (· ∈ Subgroup.center (DihedralGroup 4)) =
        ({1, DihedralGroup.r 2} : Finset (DihedralGroup 4)) := by
      ext g
      simp [mem_center_D8_iff]
    rw [heq]
    decide
  rw [← hcard, Fintype.card_subtype]

private theorem natCard_subgroup_prod {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) :
    Nat.card (A.prod B) = Nat.card A * Nat.card B := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem card_counterZ : Nat.card counterZ = 4 := by
  change Nat.card ((Subgroup.center (DihedralGroup 4)).prod
    (⊤ : Subgroup (Multiplicative (ZMod 2)))) = 4
  rw [natCard_subgroup_prod, card_center_D8, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

private theorem card_counterZ1 : Nat.card counterZ1 = 2 := by
  change Nat.card ((Subgroup.center (DihedralGroup 4)).prod
    (⊥ : Subgroup (Multiplicative (ZMod 2)))) = 2
  rw [natCard_subgroup_prod, card_center_D8, Subgroup.card_bot, mul_one]

private theorem annZ_counterZ_r1 :
    annZ counterZ_le_center (ConjClasses.mk ((DihedralGroup.r 1, 1) : CounterG)) = counterZ1 := by
  ext ⟨a, b⟩
  rw [mem_annZ_iff]
  constructor
  · rintro ⟨⟨ha, _⟩, hfix⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hfix
    obtain ⟨⟨x, y⟩, hxy⟩ := hfix
    have h2 : b = 1 := by
      have hy : y * (b * 1) * y⁻¹ = 1 := congrArg Prod.snd hxy
      rw [mul_one, mul_comm y b, mul_assoc, mul_inv_cancel, mul_one] at hy
      exact hy
    exact ⟨ha, Subgroup.mem_bot.mpr h2⟩
  · rintro ⟨ha, hb⟩
    have hb1 : b = 1 := Subgroup.mem_bot.mp hb
    subst hb1
    refine ⟨⟨ha, trivial⟩, ?_⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    rcases (mem_center_D8_iff a).mp ha with rfl | rfl
    · exact ⟨1, by simp⟩
    · refine ⟨(DihedralGroup.sr 0, 1), ?_⟩
      apply Prod.ext
      · change DihedralGroup.sr 0 * (DihedralGroup.r 2 * DihedralGroup.r 1) *
            (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r 1
        decide
      · simp

private theorem one_lt_kappa_counterZ1 : 1 < kappa counterZ_le_center counterZ1 := by
  classical
  let _ : Fintype {X : Subgroup CounterG // X ≤ counterZ1} := Fintype.ofFinite _
  rw [kappa_eq_prod]
  let topSub : {X : Subgroup CounterG // X ≤ counterZ1} := ⟨counterZ1, le_rfl⟩
  have hmem : topSub ∈ (Finset.univ : Finset {X : Subgroup CounterG // X ≤ counterZ1}) :=
    Finset.mem_univ _
  have hterm : 2 ≤ Nat.card counterZ1 ^ orbitIndexCard counterZ_le_center counterZ1 := by
    rw [card_counterZ1]
    have hpos : 0 < orbitIndexCard counterZ_le_center counterZ1 := by
      rw [orbitIndexCard_def]
      have _ : Nonempty {q : ConjClasses (CounterG ⧸ counterZ) //
          orbitAnnZ counterZ_le_center q = counterZ1} :=
        ⟨⟨ConjClasses.map (QuotientGroup.mk' counterZ)
            (ConjClasses.mk ((DihedralGroup.r 1, 1) : CounterG)), by
          rw [orbitAnnZ_map_mk, annZ_counterZ_r1]⟩⟩
      exact Nat.card_pos
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ orbitIndexCard counterZ_le_center counterZ1 :=
        Nat.pow_le_pow_right (by omega) hpos
  let f : {X : Subgroup CounterG // X ≤ counterZ1} → ℕ :=
    fun X ↦ Nat.card X.1 ^ orbitIndexCard counterZ_le_center X.1
  have hsplit : f topSub * ∏ X ∈ Finset.univ.erase topSub, f X = ∏ X : _, f X :=
    Finset.mul_prod_erase Finset.univ f hmem
  have hrest : 1 ≤ ∏ X ∈ Finset.univ.erase topSub, f X :=
    Finset.one_le_prod fun X _ ↦ Nat.one_le_pow _ _ Nat.card_pos
  have hlt : 1 < f topSub * ∏ X ∈ Finset.univ.erase topSub, f X := by
    calc
      1 < 2 := by omega
      _ ≤ f topSub := hterm
      _ ≤ f topSub * ∏ X ∈ Finset.univ.erase topSub, f X :=
        Nat.le_mul_of_pos_right _ hrest
  exact hlt.trans_eq hsplit

private theorem card_char_ker_eq_le_div {G : Type*} [Group G] [Finite G]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) (hNZ : N ≤ Z) :
    Nat.card {φ : Z →* ℂˣ // centralKer hZ φ = N} ≤ Nat.card Z / Nat.card N := by
  classical
  have : (N.subgroupOf Z).Normal := normal_subgroupOf_center hZ N
  have _ : IsMulCommutative (Z ⧸ N.subgroupOf Z) :=
    ⟨⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      exact Subtype.ext (Subgroup.mem_center_iff.mp (hZ y.2) x.1)⟩⟩
  have hle : Nat.card {φ : Z →* ℂˣ // centralKer hZ φ = N} ≤
      Nat.card {φ : Z →* ℂˣ // N ≤ centralKer hZ φ} := by
    let _ : Fintype {φ : Z →* ℂˣ // centralKer hZ φ = N} := Fintype.ofFinite _
    let _ : Fintype {φ : Z →* ℂˣ // N ≤ centralKer hZ φ} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let g : {φ : Z →* ℂˣ // centralKer hZ φ = N} → {φ : Z →* ℂˣ // N ≤ centralKer hZ φ} :=
      fun φ ↦ ⟨φ.1, φ.2.ge⟩
    have hginj : Function.Injective g := by
      rintro ⟨φ₁, _⟩ ⟨φ₂, _⟩ h
      exact Subtype.ext (by simpa [g] using h)
    exact Fintype.card_le_of_injective g hginj
  have heq : Nat.card {φ : Z →* ℂˣ // N ≤ centralKer hZ φ} = Nat.card Z / Nat.card N := by
    rw [← Nat.card_congr (charQuotEquiv hZ N hNZ), natCard_monoidHom_units_eq]
    have hmul : Nat.card (Z ⧸ N.subgroupOf Z) * Nat.card (N.subgroupOf Z) = Nat.card Z :=
      Subgroup.index_mul_card (N.subgroupOf Z)
    have hsub : Nat.card (N.subgroupOf Z) = Nat.card N :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hNZ x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hsub] at hmul
    exact (Nat.div_eq_of_eq_mul_left Nat.card_pos hmul.symm).symm
  exact hle.trans_eq heq

private theorem card_char_ker_counterZ1_lt_div :
    Nat.card {φ : counterZ →* ℂˣ // centralKer counterZ_le_center φ = counterZ1} <
      Nat.card counterZ / Nat.card counterZ1 := by
  classical
  have : (counterZ1.subgroupOf counterZ).Normal := normal_subgroupOf_center counterZ_le_center _
  have hdiv : Nat.card counterZ / Nat.card counterZ1 = 2 := by
    rw [card_counterZ, card_counterZ1]
  rw [hdiv]
  have _ : IsMulCommutative (counterZ ⧸ counterZ1.subgroupOf counterZ) :=
    ⟨⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      exact Subtype.ext (Subgroup.mem_center_iff.mp (counterZ_le_center y.2) x.1)⟩⟩
  have htot :
      Nat.card {φ : counterZ →* ℂˣ // counterZ1 ≤ centralKer counterZ_le_center φ} = 2 := by
    rw [← Nat.card_congr (charQuotEquiv counterZ_le_center counterZ1 counterZ1_le_counterZ),
      natCard_monoidHom_units_eq]
    have hmul : Nat.card (counterZ ⧸ counterZ1.subgroupOf counterZ) *
        Nat.card (counterZ1.subgroupOf counterZ) = Nat.card counterZ :=
      Subgroup.index_mul_card _
    have hsub : Nat.card (counterZ1.subgroupOf counterZ) = Nat.card counterZ1 :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, counterZ1_le_counterZ x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hsub, card_counterZ, card_counterZ1] at hmul
    omega
  have hne : counterZ1 ≠ counterZ := by
    intro h
    have h1 : Nat.card counterZ1 = Nat.card counterZ :=
      congrArg (fun H : Subgroup CounterG ↦ Nat.card H) h
    rw [card_counterZ1, card_counterZ] at h1
    omega
  let _ : Fintype {φ : counterZ →* ℂˣ // centralKer counterZ_le_center φ = counterZ1} :=
    Fintype.ofFinite _
  let _ : Fintype {φ : counterZ →* ℂˣ // counterZ1 ≤ centralKer counterZ_le_center φ} :=
    Fintype.ofFinite _
  let f : {φ : counterZ →* ℂˣ // centralKer counterZ_le_center φ = counterZ1} →
      {φ : counterZ →* ℂˣ // counterZ1 ≤ centralKer counterZ_le_center φ} :=
    fun φ ↦ ⟨φ.1, φ.2.ge⟩
  have hfinj : Function.Injective f := by
    rintro ⟨φ₁, _⟩ ⟨φ₂, _⟩ h
    exact Subtype.ext (by simpa [f] using h)
  have h1mem : (⟨1, by rw [centralKer_one]; exact counterZ1_le_counterZ⟩ :
      {φ : counterZ →* ℂˣ // counterZ1 ≤ centralKer counterZ_le_center φ}) ∉ Set.range f := by
    rintro ⟨⟨φ, hφ⟩, h1⟩
    have hφ1 : φ = 1 := congrArg Subtype.val h1
    subst hφ1
    rw [centralKer_one] at hφ
    exact hne hφ.symm
  have hlt : Fintype.card {φ : counterZ →* ℂˣ // centralKer counterZ_le_center φ = counterZ1} <
      Fintype.card {φ : counterZ →* ℂˣ // counterZ1 ≤ centralKer counterZ_le_center φ} := by
    have hss : Finset.univ.image f ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ h1mem ?_⟩
      have hmem := heq.symm ▸ Finset.mem_univ
        (⟨1, by rw [centralKer_one]; exact counterZ1_le_counterZ⟩ :
          {φ : counterZ →* ℂˣ // counterZ1 ≤ centralKer counterZ_le_center φ})
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact ⟨x, hx⟩
    calc
      Fintype.card _ = (Finset.univ.image f).card :=
        (Finset.card_image_of_injective _ hfinj).symm
      _ < (Finset.univ : Finset _).card := Finset.card_lt_card hss
      _ = Fintype.card _ := Finset.card_univ
  rw [Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card] at htot
  omega

/-- Finite type instance on subgroups of `CounterG` contained in `counterZ`. -/
noncomputable scoped instance instFintypeSubgroupCounterZ :
    Fintype {N : Subgroup CounterG // N ≤ counterZ} :=
  Fintype.ofFinite _

/-- **Disproof of Theorem 3.8 (`\label{thm4-12}`, `\label{gram3-20}`, line 974) as stated**:
on $G = D_8 \times C_2$ and $Z = Z(D_8) \times C_2 \le Z(G)$, the paper's right-hand side
$(\prod_{N \le Z} \kappa_N(G)^{|Z/N|})^2 \cdot \prod_{\phi \in \mathrm{Irr}(Z)}
\mu_{\bar\phi}(G/\ker\phi)$ is strictly larger than $h(G)^2$. -/
theorem erratum_thm3_8_counterexample :
    (Group.haradaNumber CounterG : ℝ) ^ 2 <
      (∏ N : {N : Subgroup CounterG // N ≤ counterZ},
        (kappa counterZ_le_center N.1 : ℝ) ^ (Nat.card counterZ / Nat.card N.1)) ^ 2 *
        ∏ φ : counterZ →* ℂˣ,
          muPhi (quotCentralSubgroup_le_center counterZ_le_center φ)
            (inducedChar counterZ_le_center φ) := by
  classical
  have htrue := haradaNumber_sq_eq_prod_subgroup_kappa_mul_prod_muPhi_quot counterZ_le_center
  set P_true : ℝ := ∏ N : {N : Subgroup CounterG // N ≤ counterZ},
    (kappa counterZ_le_center N.1 : ℝ) ^
      Nat.card {φ : counterZ →* ℂˣ // centralKer counterZ_le_center φ = N.1}
  set P_paper : ℝ := ∏ N : {N : Subgroup CounterG // N ≤ counterZ},
    (kappa counterZ_le_center N.1 : ℝ) ^ (Nat.card counterZ / Nat.card N.1)
  set Q : ℝ := ∏ φ : counterZ →* ℂˣ,
    muPhi (quotCentralSubgroup_le_center counterZ_le_center φ)
      (inducedChar counterZ_le_center φ)
  have hP_true_pos : 0 < P_true :=
    Finset.prod_pos fun N _ ↦ pow_pos (Nat.cast_pos.mpr (kappa_pos counterZ_le_center N.1)) _
  have hQ_pos : 0 < Q := by
    have hsq_pos : (0 : ℝ) < (Group.haradaNumber CounterG : ℝ) ^ 2 :=
      pow_pos (by exact_mod_cast Group.haradaNumber_pos CounterG) 2
    rw [htrue] at hsq_pos
    exact pos_of_mul_pos_right hsq_pos (sq_nonneg P_true)
  have hP_lt : P_true < P_paper := by
    let f : {N : Subgroup CounterG // N ≤ counterZ} → ℕ := fun N ↦
      kappa counterZ_le_center N.1 ^
        Nat.card {φ : counterZ →* ℂˣ // centralKer counterZ_le_center φ = N.1}
    let g : {N : Subgroup CounterG // N ≤ counterZ} → ℕ := fun N ↦
      kappa counterZ_le_center N.1 ^ (Nat.card counterZ / Nat.card N.1)
    have hnat : ∏ N : {N : Subgroup CounterG // N ≤ counterZ}, f N <
        ∏ N : {N : Subgroup CounterG // N ≤ counterZ}, g N := by
      let z1 : {N : Subgroup CounterG // N ≤ counterZ} := ⟨counterZ1, counterZ1_le_counterZ⟩
      have hterm_lt : f z1 < g z1 :=
        Nat.pow_lt_pow_right one_lt_kappa_counterZ1 card_char_ker_counterZ1_lt_div
      have hrest_le : ∏ N ∈ Finset.univ.erase z1, f N ≤ ∏ N ∈ Finset.univ.erase z1, g N :=
        Finset.prod_le_prod fun N _ ↦
          Nat.pow_le_pow_right (kappa_pos counterZ_le_center N.1)
            (card_char_ker_eq_le_div counterZ_le_center N.1 N.2)
      have hrest_pos : 0 < ∏ N ∈ Finset.univ.erase z1, f N :=
        Finset.prod_pos fun N _ ↦ Nat.pow_pos (kappa_pos counterZ_le_center N.1)
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ z1),
        ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ z1)]
      calc
        f z1 * ∏ N ∈ Finset.univ.erase z1, f N
            < g z1 * ∏ N ∈ Finset.univ.erase z1, f N :=
          Nat.mul_lt_mul_of_pos_right hterm_lt hrest_pos
        _ ≤ g z1 * ∏ N ∈ Finset.univ.erase z1, g N :=
          Nat.mul_le_mul_left _ hrest_le
    have hP1 : P_true = ((∏ N : {N : Subgroup CounterG // N ≤ counterZ}, f N : ℕ) : ℝ) := by
      simp only [P_true, f, Nat.cast_prod, Nat.cast_pow]
    have hP2 : P_paper = ((∏ N : {N : Subgroup CounterG // N ≤ counterZ}, g N : ℕ) : ℝ) := by
      simp only [P_paper, g, Nat.cast_prod, Nat.cast_pow]
    rw [hP1, hP2]
    exact_mod_cast hnat
  rw [htrue]
  exact mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith) hP_lt) hQ_pos

end ErratumTheorem38

section ErratumProposition45

/-- **Disproof of the line 1757 proof claim in Proposition 4.5 (`\label{prop-Mp}`)**:
for $p = 3$ and $d = 3$, the modular maximal-cyclic group $M(3^3)$ (`ModularMaximalCyclicGroup 3 0`)
has derived subgroup of order $3 \ne 2$. -/
theorem erratum_prop4_5_proof_order_counterexample :
    Nat.card (commutator (ModularMaximalCyclicGroup 3 0)) = 3 ∧
      Nat.card (commutator (ModularMaximalCyclicGroup 3 0)) ≠ 2 := by
  have hcard : Nat.card (commutator (ModularMaximalCyclicGroup 3 0)) = 3 :=
    ModularMaximalCyclicGroup.natCard_commutator (by decide : Nat.Prime 3) 0
  exact ⟨hcard, by omega⟩

end ErratumProposition45

section ErratumProposition46

/-- Presentation group
$\langle \sigma, \tau \mid \sigma^4 = \tau^2 = 1,\, \sigma^\tau = \sigma \rangle$
obtained by substituting $n = 3$ into the semidihedral presentation of Proposition 4.6. -/
abbrev SD8PresentationGroup : Type :=
  SplitMetacyclicGroup 4 2 (1 : (ZMod 4)ˣ) (one_pow 2)

/-- `SD8PresentationGroup` is finite (of order `8`). -/
scoped instance instFiniteSD8PresentationGroup : Finite SD8PresentationGroup :=
  Finite.of_injective
    (fun g : SD8PresentationGroup ↦ (g.left, g.right))
    fun a b h ↦ by
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h

/-- **Disproof of Proposition 4.6 (`\label{propsd}`, line 1770) at `n = 3`**:
the presentation $\langle \sigma, \tau \mid \sigma^{2^{3-1}} = \tau^2 = 1,\,
\sigma^\tau = \sigma^{2^{3-2} - 1} = \sigma \rangle$ defines the abelian group
`SD8PresentationGroup` of order `8` (isomorphic to $C_4 \times C_2$), whose Harada number is
`1 ≠ 2 ^ (2 * (3 - 2))` and whose commutator subgroup has order `1`. -/
theorem erratum_prop4_6_n3_counterexample :
    ∃ (σ τ : SD8PresentationGroup),
      Nat.card SD8PresentationGroup = 2 ^ 3 ∧
      σ ^ (2 ^ (3 - 1)) = 1 ∧
      τ ^ 2 = 1 ∧
      τ⁻¹ * σ * τ = σ ^ (2 ^ (3 - 2) - 1) ∧
      Subgroup.closure ({σ, τ} : Set SD8PresentationGroup) = ⊤ ∧
      Group.haradaNumber SD8PresentationGroup = 1 ∧
      Group.haradaNumber SD8PresentationGroup ≠ (2 : ℚ) ^ (2 * (3 - 2)) ∧
      Nat.card (commutator SD8PresentationGroup) = 1 := by
  let σ : SD8PresentationGroup := SplitMetacyclicGroup.a 4 2 1 (one_pow 2)
  let τ : SD8PresentationGroup := SplitMetacyclicGroup.s 4 2 1 (one_pow 2)
  have hcomm : IsMulCommutative SD8PresentationGroup :=
    (SplitMetacyclicGroup.isMulCommutative_iff 4 2 1 (one_pow 2)).mpr rfl
  have hcard : Nat.card SD8PresentationGroup = 2 ^ 3 := by
    rw [SplitMetacyclicGroup.nat_card]
    norm_num
  have hσ : σ ^ (2 ^ (3 - 1)) = 1 := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 4))) ^ 4 = 1
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  have hτ : τ ^ 2 = 1 := by
    change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))) ^ 2 = 1
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  have hconj : τ⁻¹ * σ * τ = σ ^ (2 ^ (3 - 2) - 1) := by
    have h1 : 2 ^ (3 - 2) - 1 = 1 := by decide
    rw [h1, pow_one, hcomm.is_comm.comm τ⁻¹ σ, mul_assoc, inv_mul_cancel, mul_one]
  have hgen : Subgroup.closure ({σ, τ} : Set SD8PresentationGroup) = ⊤ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have hleft : SemidirectProduct.inl g.left ∈
        Subgroup.closure ({σ, τ} : Set SD8PresentationGroup) := by
      have hmem_σ : σ ∈ Subgroup.closure ({σ, τ} : Set SD8PresentationGroup) :=
        Subgroup.subset_closure (by simp)
      have hpow : σ ^ (Multiplicative.toAdd g.left).val = SemidirectProduct.inl g.left := by
        have : g.left = Multiplicative.ofAdd (Multiplicative.toAdd g.left) :=
          (ofAdd_toAdd g.left).symm
        rw [this]
        change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 4))) ^
            (Multiplicative.toAdd g.left).val = _
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [← hpow]
      exact Subgroup.pow_mem _ hmem_σ _
    have hright : SemidirectProduct.inr g.right ∈
        Subgroup.closure ({σ, τ} : Set SD8PresentationGroup) := by
      have hmem_τ : τ ∈ Subgroup.closure ({σ, τ} : Set SD8PresentationGroup) :=
        Subgroup.subset_closure (by simp)
      have hpow : τ ^ (Multiplicative.toAdd g.right).val = SemidirectProduct.inr g.right := by
        have : g.right = Multiplicative.ofAdd (Multiplicative.toAdd g.right) :=
          (ofAdd_toAdd g.right).symm
        rw [this]
        change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))) ^
            (Multiplicative.toAdd g.right).val = _
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [← hpow]
      exact Subgroup.pow_mem _ hmem_τ _
    have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext <;> simp
    rw [hg]
    exact Subgroup.mul_mem _ hleft hright
  have hh : Group.haradaNumber SD8PresentationGroup = 1 :=
    Group.haradaNumber_eq_one_of_isMulCommutative
  have hc : Nat.card (commutator SD8PresentationGroup) = 1 := by
    have hbot : commutator SD8PresentationGroup = ⊥ := by
      rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [Subgroup.mem_bot, commutatorElement_def, hcomm.is_comm.comm x y, mul_assoc y x,
        mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [hbot, Subgroup.card_bot]
  exact ⟨σ, τ, hcard, hσ, hτ, hconj, hgen, hh, by rw [hh]; norm_num, hc⟩

end ErratumProposition46

end Papers.arxiv_2408_16242
