module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Maini, "Multi-EGS-groups: exponent of
   congruence quotients", arXiv:2403.13715, https://arxiv.org/abs/2403.13715, DOI:
   https://doi.org/10.1007/s00605-024-02045-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Papers.arxiv_2403_13715.NonPeriodic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# GGS Section Surjectivity, Infiniteness, Conjugacy Normalization, and LCS Quotient Calculus

This module formalizes the structural prerequisites on GGS-groups and multi-EGS-groups invoked in
Sections 1 and 3 of Elena Maini, *Multi-EGS-groups: exponent of congruence quotients*
(`arXiv:2403.13715`, `main.tex`), under standard Lean axioms on
`TreeAut (Fin p)` (branching over $\gamma_3(G)$ and $\gamma_2(G)$ is formalized in
`Papers.arxiv_2403_13715.GgsBranching`):

1. **Defining-vector symmetry and constancy predicates (`IsSymmetricVec`, `IsConstantVec`)**:
   Characterization of symmetric and constant defining vectors $e \in (\mathbb{F}_p)^{p-1}$,
   together with non-constancy and $3 \le p$ for periodic non-zero defining vectors.
2. **First-level section surjectivity and infiniteness
   (`restrictLetter_surjective_levelStabilizer_ggsGroup`, `infinite_ggsGroup`,
   `IsGgsGroup.infinite`, `IsMultiEgsGroup.infinite`)**:
   Surjectivity of $\psi \pi_x : \mathrm{St}_G(1) \to G$ (Fernández-Alcober and Zugadi-Reizabal,
   Proposition 2.2) and infiniteness of every GGS-group and multi-EGS-group (Vovkivsky, Theorem 1).
3. **Affine diagonal conjugacy normalization (`exists_conj_ggsGroup_first_eq_one`)**:
   Conjugating any GGS-group ($e \ne 0$) by a diagonal affine tree automorphism `mapList τ` to a
   GGS-group with $e_0 = 1$, preserving zero-sum, constancy, and symmetry (Fernández-Alcober and
   Zugadi-Reizabal, Theorem 2.16).
4. **Lower central series generation and quotient calculus in $\gamma_2(G)/\gamma_3(G)$**:
   Normal-closure criteria for `(ggsGroup e).lowerCentralSeries 1` ($\gamma_2(G)$) and
   `(ggsGroup e).lowerCentralSeries 2` ($\gamma_3(G)$), $[a, c]^p \in \gamma_3(G)$, and centrality
   and bilinearity of commutators in $G / \gamma_3(G)$ (`ggsLcsTwoSubgroup`).

## Main declarations

- `IsSymmetricVec`, `IsConstantVec`, `not_isConstantVec_of_ne_zero_of_sum_eq_zero`,
  `three_le_of_ne_zero_of_sum_eq_zero`, `not_isSymmetricVec_of_eq_three_of_not_isConstantVec`
- `restrictLetter_surjective_levelStabilizer_ggsGroup`, `infinite_ggsGroup`,
  `IsGgsGroup.infinite`, `IsMultiEgsGroup.infinite`
- `exists_conj_ggsGroup_first_eq_one`
- `lowerCentralSeries_one_ggsGroup_le_of_normal`, `lowerCentralSeries_two_ggsGroup_le_of_normal`,
  `commutatorElement_rootedCycle_directedAutomorphism_pow_mem_lcs_two`, `ggsLcsTwoSubgroup`

## Source correspondence

Anchored to `main.tex`:

- Section 1, infiniteness of GGS-groups and multi-EGS-groups (l. 178): `infinite_ggsGroup`,
  `IsGgsGroup.infinite`, `IsMultiEgsGroup.infinite`.
- Section 3, Lemma `\label{L5}` prerequisites (ll. 538–628):
  `restrictLetter_surjective_levelStabilizer_ggsGroup` (l. 538),
  `exists_conj_ggsGroup_first_eq_one` (l. 545),
  `IsSymmetricVec`, `IsConstantVec`, `not_isConstantVec_of_ne_zero_of_sum_eq_zero`,
  `three_le_of_ne_zero_of_sum_eq_zero` (l. 571),
  `commutatorElement_rootedCycle_directedAutomorphism_pow_mem_lcs_two` (l. 609),
  and the quotient calculus in `ggsLcsTwoSubgroup` (ll. 600–628).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing commutatorElement

/-! ### 1. Defining-Vector Symmetry and Constancy Predicates -/

/-- A defining vector $e \in (\mathbb{F}_p)^{p-1}$ is symmetric if $e_i = e_{p-2-i}$ for every
index $i \in \mathrm{Fin}(p - 1)$. -/
@[expose] def IsSymmetricVec {p : ℕ} (e : Fin (p - 1) → ZMod p) : Prop :=
  ∀ i : Fin (p - 1), e i = e ⟨p - 2 - i.val, by omega⟩

/-- Definitional unfolding of `IsSymmetricVec e`. -/
theorem isSymmetricVec_def {p : ℕ} (e : Fin (p - 1) → ZMod p) :
    IsSymmetricVec e = ∀ i : Fin (p - 1), e i = e ⟨p - 2 - i.val, by omega⟩ := rfl

@[simp, grind =]
theorem isSymmetricVec_iff {p : ℕ} {e : Fin (p - 1) → ZMod p} :
    IsSymmetricVec e ↔ ∀ i : Fin (p - 1), e i = e ⟨p - 2 - i.val, by omega⟩ := Iff.rfl

/-- A defining vector $e \in (\mathbb{F}_p)^{p-1}$ is constant if all its entries are equal. -/
@[expose] def IsConstantVec {p : ℕ} (e : Fin (p - 1) → ZMod p) : Prop :=
  ∀ i j : Fin (p - 1), e i = e j

/-- Definitional unfolding of `IsConstantVec e`. -/
theorem isConstantVec_def {p : ℕ} (e : Fin (p - 1) → ZMod p) :
    IsConstantVec e = ∀ i j : Fin (p - 1), e i = e j := rfl

@[simp, grind =]
theorem isConstantVec_iff {p : ℕ} {e : Fin (p - 1) → ZMod p} :
    IsConstantVec e ↔ ∀ i j : Fin (p - 1), e i = e j := Iff.rfl

/-- Every constant defining vector is symmetric. -/
theorem IsConstantVec.isSymmetricVec {p : ℕ} {e : Fin (p - 1) → ZMod p} (h : IsConstantVec e) :
    IsSymmetricVec e :=
  fun i ↦ h i ⟨p - 2 - i.val, by omega⟩

/-- Every non-constant defining vector is non-zero. -/
theorem ne_zero_of_not_isConstantVec {p : ℕ} {e : Fin (p - 1) → ZMod p}
    (h : ¬ IsConstantVec e) : e ≠ 0 := by
  rintro rfl
  exact h fun _ _ ↦ rfl

/-- If a defining vector over a prime $p$ is non-constant, then $3 \le p$. -/
theorem three_le_of_not_isConstantVec {p : ℕ} [Fact p.Prime] {e : Fin (p - 1) → ZMod p}
    (h : ¬ IsConstantVec e) : 3 ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_contra hlt
  have hp : p = 2 := by omega
  subst hp
  exact h fun i j ↦ by
    have hij : i = j := Fin.ext (by omega)
    rw [hij]

/-- A non-zero defining vector with zero coordinate sum over a prime $p$ cannot be constant. -/
theorem not_isConstantVec_of_ne_zero_of_sum_eq_zero {p : ℕ} [Fact p.Prime]
    {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) (hsum : ∑ i : Fin (p - 1), e i = 0) :
    ¬ IsConstantVec e := by
  intro hc
  have hex : ∃ i₀ : Fin (p - 1), e i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum' : ((p - 1 : ℕ) : ZMod p) * e i₀ = 0 := by
    calc
      ((p - 1 : ℕ) : ZMod p) * e i₀ = ∑ _ : Fin (p - 1), e i₀ := by simp
      _ = ∑ i : Fin (p - 1), e i := Finset.sum_congr rfl fun i _ ↦ (hc i i₀).symm
      _ = 0 := hsum
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hp_lt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
  have hcast_ne : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ p - 1 := (ZMod.natCast_eq_zero_iff (p - 1) p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hp_pos hp_lt hdvd
  exact hi₀ ((mul_eq_zero.mp hsum').resolve_left hcast_ne)

/-- If a non-zero defining vector over a prime $p$ has zero coordinate sum, then $3 \le p$. -/
theorem three_le_of_ne_zero_of_sum_eq_zero {p : ℕ} [Fact p.Prime]
    {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) (hsum : ∑ i : Fin (p - 1), e i = 0) : 3 ≤ p :=
  three_le_of_not_isConstantVec (not_isConstantVec_of_ne_zero_of_sum_eq_zero he hsum)

/-- For $p = 3$, every non-constant defining vector is non-symmetric. -/
theorem not_isSymmetricVec_of_eq_three_of_not_isConstantVec {p : ℕ} (hp : p = 3)
    {e : Fin (p - 1) → ZMod p} (hnc : ¬ IsConstantVec e) : ¬ IsSymmetricVec e := by
  subst hp
  intro hs
  apply hnc
  intro i j
  have h01 : e ⟨0, by omega⟩ = e ⟨1, by omega⟩ := hs ⟨0, by omega⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

/-! ### 2. First-Level Section Surjectivity and Infiniteness -/

/-- For any $h \in \mathrm{St}_G(1)$, $(g h)|_x = g|_x h|_x$ for all $x \in \mathrm{Fin}\,p$. -/
theorem restrictLetter_mul_of_mem_levelStabilizer_one {p : ℕ}
    {G : Subgroup (TreeAut (Fin p))} {g h : TreeAut (Fin p)}
    (hh : h ∈ levelStabilizer G 1) (x : Fin p) :
    (g * h).restrictLetter x = g.restrictLetter x * h.restrictLetter x := by
  rw [restrictLetter_mul, (mem_levelStabilizer_one_iff.mp hh).2, Equiv.Perm.one_apply]

/-- For any $g \in \mathrm{St}_G(1)$, $(g^{-1})|_x = (g|_x)^{-1}$ for all
$x \in \mathrm{Fin}\,p$. -/
theorem restrictLetter_inv_of_mem_levelStabilizer_one {p : ℕ}
    {G : Subgroup (TreeAut (Fin p))} {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer G 1) (x : Fin p) :
    g⁻¹.restrictLetter x = (g.restrictLetter x)⁻¹ := by
  rw [restrictLetter_inv, firstLevelPerm_inv, (mem_levelStabilizer_one_iff.mp hg).2, inv_one,
    Equiv.Perm.one_apply]

/-- For any $g \in \mathrm{St}_G(1)$ and $n \in \mathbb{N}$, $(g^n)|_x = (g|_x)^n$ for all
$x \in \mathrm{Fin}\,p$. -/
theorem restrictLetter_pow_of_mem_levelStabilizer_one {p : ℕ}
    {G : Subgroup (TreeAut (Fin p))} {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer G 1) (n : ℕ) (x : Fin p) :
    (g ^ n).restrictLetter x = g.restrictLetter x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, restrictLetter_mul_of_mem_levelStabilizer_one hg, ih]

section SectionSurjectivityAndInfiniteness

variable {p : ℕ} [Fact p.Prime]

/-- First-level section surjectivity for GGS-groups: for every $e \ne 0$ and
$x \in \mathrm{Fin}\,p$, the restriction map $\mathrm{St}_G(1) \to G$, $h \mapsto h|_x$, is
surjective. -/
theorem restrictLetter_surjective_levelStabilizer_ggsGroup {e : Fin (p - 1) → ZMod p}
    (he : e ≠ 0) (x : Fin p) :
    ∀ g ∈ ggsGroup e, ∃ h ∈ levelStabilizer (ggsGroup e) 1, h.restrictLetter x = g := by
  intro g hg
  rw [ggsGroup_def] at hg
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∃ h ∈ levelStabilizer (ggsGroup e) 1, h.restrictLetter x = g)
    ?_ ?_ ?_ ?_ hg
  · rintro _ (rfl | rfl)
    · have hex : ∃ i : Fin (p - 1), e i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact he (funext hall)
      obtain ⟨i, hi⟩ := hex
      let k : Fin p := x - lastRay p - ((i.val + 1 : ℕ) : Fin p)
      have hsub : x - (lastRay p + k) = ((i.val + 1 : ℕ) : Fin p) := by
        simp only [k]
        ring
      have hne : x ≠ lastRay p + ((k.val : ℤ) : Fin p) := by
        intro hEq
        have hcast : ((k.val : ℤ) : Fin p) = k := by simp
        rw [hcast] at hEq
        have h0 : ((i.val + 1 : ℕ) : Fin p) = 0 := by rw [← hsub, hEq, sub_self]
        have hval := congrArg Fin.val h0
        have hlt : i.val + 1 < p := by omega
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt, Fin.val_zero] at hval
        omega
      have hidx : cyclicShiftIdx hne = i := by
        have hcast : ((k.val : ℤ) : Fin p) = k := by simp
        have hlt : i.val + 1 < p := by omega
        ext
        rw [val_cyclicShiftIdx, hcast, hsub, Fin.val_natCast, Nat.mod_eq_of_lt hlt]
        omega
      let h₀ : TreeAut (Fin p) := ggsConj e (k.val : ℤ)
      have hh₀ : h₀ ∈ levelStabilizer (ggsGroup e) 1 :=
        ggsConj_mem_levelStabilizer_one e (k.val : ℤ)
      refine ⟨h₀ ^ (e i)⁻¹.val, (levelStabilizer (ggsGroup e) 1).pow_mem hh₀ _, ?_⟩
      rw [restrictLetter_pow_of_mem_levelStabilizer_one hh₀,
        restrictLetter_ggsConj_of_ne e (k.val : ℤ) hne, hidx, rootedCycleZMod_pow,
        ZMod.natCast_zmod_val, inv_mul_cancel₀ hi, rootedCycleZMod_one]
    · refine ⟨ggsConj e ((x - lastRay p).val : ℤ),
        ggsConj_mem_levelStabilizer_one e _, ?_⟩
      have hx : lastRay p + (((x - lastRay p).val : ℤ) : Fin p) = x := by
        simp [add_sub_cancel]
      have hself := restrictLetter_ggsConj_self e ((x - lastRay p).val : ℤ)
      rwa [hx] at hself
  · exact ⟨1, (levelStabilizer (ggsGroup e) 1).one_mem, one_restrictLetter x⟩
  · rintro g₁ g₂ _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ * h₂, (levelStabilizer (ggsGroup e) 1).mul_mem hh₁ hh₂,
      restrictLetter_mul_of_mem_levelStabilizer_one hh₂ x⟩
  · rintro g₁ _ ⟨h₁, hh₁, rfl⟩
    exact ⟨h₁⁻¹, (levelStabilizer (ggsGroup e) 1).inv_mem hh₁,
      restrictLetter_inv_of_mem_levelStabilizer_one hh₁ x⟩

/-- Every GGS-group with non-zero defining vector is infinite. -/
theorem infinite_ggsGroup {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) : Infinite (ggsGroup e) := by
  by_contra hnot
  have hfin : Finite (ggsGroup e) := not_infinite_iff_finite.mp hnot
  let H : Subgroup (ggsGroup e) := (levelStabilizer (ggsGroup e) 1).subgroupOf (ggsGroup e)
  let φ : H → ggsGroup e := fun h ↦
    ⟨h.1.1.restrictLetter 0, isSelfSimilar_ggsGroup e h.1.1 h.1.2 [0]⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨h, hh, hres⟩ := restrictLetter_surjective_levelStabilizer_ggsGroup he 0 g hg
    exact ⟨⟨⟨h, hh.1⟩, hh⟩, Subtype.ext hres⟩
  have hle : Nat.card (ggsGroup e) ≤ Nat.card H := Nat.card_le_card_of_surjective φ hsurj
  have hne_top : H ≠ ⊤ := by
    intro htop
    have hmem : (⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e) ∈ H := by
      rw [htop]
      trivial
    exact rootedCycle_notMem_levelStabilizer_one hmem
  have hindex_ne_one : H.index ≠ 1 := by
    intro h1
    exact hne_top (Subgroup.index_eq_one.mp h1)
  have hindex_pos : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hindex_ge : 2 ≤ H.index := by omega
  have hcard_pos : 0 < Nat.card H := Nat.card_pos
  have hmul : Nat.card H * H.index = Nat.card (ggsGroup e) := Subgroup.card_mul_index H
  have hlt : Nat.card H < Nat.card (ggsGroup e) := by
    rw [← hmul]
    nlinarith
  exact not_lt_of_ge hle hlt

/-- Every GGS-group is infinite. -/
theorem IsGgsGroup.infinite {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) : Infinite G := by
  obtain ⟨e, he, rfl⟩ := isGgsGroup_iff_exists_ne_zero.mp hG
  exact infinite_ggsGroup he

/-- Every multi-EGS-group is infinite. -/
theorem IsMultiEgsGroup.infinite {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) :
    Infinite K := by
  obtain ⟨E, ⟨j, hj⟩, rfl⟩ := hK
  have hex : ∃ e ∈ E j, e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hj
    ext e
    simp only [Submodule.mem_bot]
    exact ⟨hall e, fun h ↦ h ▸ (E j).zero_mem⟩
  obtain ⟨e, he_mem, he_ne⟩ := hex
  let H : Subgroup (TreeAut (Fin p)) :=
    Subgroup.closure ({rootedCycle p, directedAutomorphism j e} : Set (TreeAut (Fin p)))
  have hHK : H ≤ multiEgsGroup E := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact rootedCycle_mem_multiEgsGroup E
    · exact directedAutomorphism_mem_multiEgsGroup he_mem
  let f : TreeAut (Fin p) := mapList (finCycle p ^ (lastRay p - j).val)
  have hconj : H.map (MulAut.conj f).toMonoidHom = ggsGroup e :=
    map_conj_rayShift_closure_eq_ggsGroup j e
  have hEquiv : H ≃* ggsGroup e :=
    (Subgroup.equivMapOfInjective H (MulAut.conj f).toMonoidHom (MulAut.conj f).injective).trans
      (MulEquiv.subgroupCongr hconj)
  have hInfH : Infinite H := Equiv.infinite_iff hEquiv.toEquiv |>.mpr (infinite_ggsGroup he_ne)
  exact Infinite.of_injective (Subgroup.inclusion hHK) (Subgroup.inclusion_injective hHK)

end SectionSurjectivityAndInfiniteness

/-! ### 3. Affine Diagonal Conjugation Reducing to $e_0 = 1$ -/

section AffineNormalization

variable {p : ℕ} [Fact p.Prime]

private lemma natCast_val_mul_fin (a b : ZMod p) :
    ((a * b).val : Fin p) = (a.val : Fin p) * (b.val : Fin p) := by
  ext
  rw [Fin.val_natCast, Fin.val_mul, Fin.val_natCast, Fin.val_natCast, ZMod.val_mul]
  simp

private lemma zmod_val_pos_of_ne_zero {a : ZMod p} (ha : a ≠ 0) : 0 < a.val := by
  by_contra h0
  have hv : a.val = 0 := by omega
  exact ha (by rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero])

private lemma zmod_val_neg_of_ne_zero {a : ZMod p} (ha : a ≠ 0) : (-a).val = p - a.val := by
  have hpos : 0 < a.val := zmod_val_pos_of_ne_zero ha
  have hlt : a.val < p := a.val_lt
  have hcast : ((p - a.val : ℕ) : ZMod p) = -a := by
    have hsum : (p - a.val) + a.val = p := Nat.sub_add_cancel hlt.le
    have h0 : ((p - a.val : ℕ) : ZMod p) + (a.val : ZMod p) = 0 := by
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private def affinePerm {m : ZMod p} (hm : m ≠ 0) : Equiv.Perm (Fin p) where
  toFun x := (m.val : Fin p) * (x + 1) - 1
  invFun x := (m⁻¹.val : Fin p) * (x + 1) - 1
  left_inv x := by
    have hmul : (m⁻¹.val : Fin p) * (m.val : Fin p) = 1 := by
      rw [← natCast_val_mul_fin, inv_mul_cancel₀ hm, ZMod.val_one, Nat.cast_one]
    calc
      (m⁻¹.val : Fin p) * ((m.val : Fin p) * (x + 1) - 1 + 1) - 1
          = ((m⁻¹.val : Fin p) * (m.val : Fin p)) * (x + 1) - 1 := by ring
      _ = x := by rw [hmul]; ring
  right_inv x := by
    have hmul : (m.val : Fin p) * (m⁻¹.val : Fin p) = 1 := by
      rw [← natCast_val_mul_fin, mul_inv_cancel₀ hm, ZMod.val_one, Nat.cast_one]
    calc
      (m.val : Fin p) * ((m⁻¹.val : Fin p) * (x + 1) - 1 + 1) - 1
          = ((m.val : Fin p) * (m⁻¹.val : Fin p)) * (x + 1) - 1 := by ring
      _ = x := by rw [hmul]; ring

private lemma affinePerm_lastRay {m : ZMod p} (hm : m ≠ 0) :
    affinePerm hm (lastRay p) = lastRay p := by
  change (m.val : Fin p) * (lastRay p + 1) - 1 = lastRay p
  rw [lastRay_add_one, mul_zero, zero_sub, lastRay_eq_neg_one]

private lemma affinePerm_symm_lastRay {m : ZMod p} (hm : m ≠ 0) :
    (affinePerm hm)⁻¹ (lastRay p) = lastRay p := by
  change (m⁻¹.val : Fin p) * (lastRay p + 1) - 1 = lastRay p
  rw [lastRay_add_one, mul_zero, zero_sub, lastRay_eq_neg_one]

private lemma affinePerm_conj_finCycle {m : ZMod p} (hm : m ≠ 0) :
    affinePerm hm * finCycle p * (affinePerm hm)⁻¹ = finCycle p ^ m.val := by
  ext x
  simp only [Equiv.Perm.mul_apply, finCycle_apply, finCycle_pow_apply]
  change ((m.val : Fin p) * (((m⁻¹.val : Fin p) * (x + 1) - 1) + 1 + 1) - 1).val =
    (x + (m.val : Fin p)).val
  have hmul : (m.val : Fin p) * (m⁻¹.val : Fin p) = 1 := by
    rw [← natCast_val_mul_fin, mul_inv_cancel₀ hm, ZMod.val_one, Nat.cast_one]
  congr 1
  calc
    (m.val : Fin p) * ((m⁻¹.val : Fin p) * (x + 1) - 1 + 1 + 1) - 1
        = ((m.val : Fin p) * (m⁻¹.val : Fin p)) * (x + 1) + (m.val : Fin p) - 1 := by ring
    _ = x + (m.val : Fin p) := by rw [hmul]; ring

private lemma mapList_affinePerm_conj_rootedCycle {m : ZMod p} (hm : m ≠ 0) :
    mapList (affinePerm hm) * rootedCycle p * (mapList (affinePerm hm))⁻¹ =
      rootedCycleZMod m := by
  rw [rootedCycle_def, rootedCycleZMod_def, rootedCycle_pow, mapList_wreathMk_conj,
    affinePerm_conj_finCycle hm]
  congr 1
  funext x
  simp

private lemma mapList_affinePerm_conj_rootedCycleZMod {m : ZMod p} (hm : m ≠ 0) (a : ZMod p) :
    mapList (affinePerm hm) * rootedCycleZMod a * (mapList (affinePerm hm))⁻¹ =
      rootedCycleZMod (m * a) := by
  rw [rootedCycleZMod_def]
  change MulAut.conj (mapList (affinePerm hm)) (rootedCycle p ^ a.val) =
    rootedCycleZMod (m * a)
  rw [map_pow]
  have h1 : MulAut.conj (mapList (affinePerm hm)) (rootedCycle p) = rootedCycleZMod m :=
    mapList_affinePerm_conj_rootedCycle hm
  rw [h1, rootedCycleZMod_pow, ZMod.natCast_zmod_val, mul_comm]

private def affineIdxPerm {m : ZMod p} (hm : m ≠ 0) : Equiv.Perm (Fin (p - 1)) where
  toFun i :=
    ⟨(m * ((i.val + 1 : ℕ) : ZMod p)).val - 1, by
      have hi : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
      have hpos : 0 < (m * ((i.val + 1 : ℕ) : ZMod p)).val :=
        zmod_val_pos_of_ne_zero (mul_ne_zero hm hi)
      have hlt : (m * ((i.val + 1 : ℕ) : ZMod p)).val < p := ZMod.val_lt _
      omega⟩
  invFun i :=
    ⟨(m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val - 1, by
      have hi : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
      have hpos : 0 < (m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val :=
        zmod_val_pos_of_ne_zero (mul_ne_zero (inv_ne_zero hm) hi)
      have hlt : (m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val < p := ZMod.val_lt _
      omega⟩
  left_inv i := by
    have hi : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
    have hpos : 0 < (m * ((i.val + 1 : ℕ) : ZMod p)).val :=
      zmod_val_pos_of_ne_zero (mul_ne_zero hm hi)
    ext
    dsimp only
    rw [Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val, inv_mul_cancel_left₀ hm,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  right_inv i := by
    have hi : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
    have hpos : 0 < (m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val :=
      zmod_val_pos_of_ne_zero (mul_ne_zero (inv_ne_zero hm) hi)
    ext
    dsimp only
    rw [Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hm,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma affineIdxPerm_symm_rev {m : ZMod p} (hm : m ≠ 0) (i : Fin (p - 1)) :
    (affineIdxPerm hm)⁻¹ ⟨p - 2 - i.val, by omega⟩ =
      ⟨p - 2 - ((affineIdxPerm hm)⁻¹ i).val, by omega⟩ := by
  have hi : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
  have hrev_cast : ((p - 2 - i.val + 1 : ℕ) : ZMod p) = -((i.val + 1 : ℕ) : ZMod p) := by
    have hsum : (p - 2 - i.val + 1) + (i.val + 1) = p := by omega
    have h0 : ((p - 2 - i.val + 1 : ℕ) : ZMod p) + ((i.val + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left h0
  have hne : m⁻¹ * ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := mul_ne_zero (inv_ne_zero hm) hi
  have hpos : 0 < (m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val := zmod_val_pos_of_ne_zero hne
  have hlt : (m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val < p := ZMod.val_lt _
  ext
  change (m⁻¹ * ((p - 2 - i.val + 1 : ℕ) : ZMod p)).val - 1 =
    p - 2 - ((m⁻¹ * ((i.val + 1 : ℕ) : ZMod p)).val - 1)
  rw [hrev_cast, mul_neg, zmod_val_neg_of_ne_zero hne]
  omega

private lemma cyclicShiftIdx_affinePerm_symm {m : ZMod p} (hm : m ≠ 0) {x : Fin p}
    (hx : x ≠ lastRay p) :
    cyclicShiftIdx (show (affinePerm hm)⁻¹ x ≠ lastRay p from fun h ↦ hx (by
      have := congrArg (affinePerm hm) h
      rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply, affinePerm_lastRay hm] at this)) =
      (affineIdxPerm hm)⁻¹ (cyclicShiftIdx hx) := by
  have hxlt : x.val < p - 1 := by
    have h1 : x.val ≠ p - 1 := fun h ↦ hx (Fin.ext h)
    have h2 : x.val < p := x.isLt
    omega
  have hx_cast : ((x.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (x.val + 1) p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
  have hne : m⁻¹ * ((x.val + 1 : ℕ) : ZMod p) ≠ 0 := mul_ne_zero (inv_ne_zero hm) hx_cast
  have hpos : 0 < (m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val := zmod_val_pos_of_ne_zero hne
  have hlt : (m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val < p := ZMod.val_lt _
  have hprod : (m⁻¹.val : Fin p) * (x + 1) =
      ((m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val : Fin p) := by
    rw [natCast_val_mul_fin]
    congr 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.cast_add, Fin.cast_val_eq_self,
      Nat.cast_one]
  have hval_inv : ((affinePerm hm)⁻¹ x).val = (m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val - 1 := by
    have h1 : (affinePerm hm)⁻¹ x =
        ((m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val : Fin p) - 1 := by
      change (m⁻¹.val : Fin p) * (x + 1) - 1 = _
      rw [hprod]
    rw [h1]
    have hsub_cast :
        (((m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val - 1 : ℕ) : Fin p) =
          ((m⁻¹ * ((x.val + 1 : ℕ) : ZMod p)).val : Fin p) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [← hsub_cast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  ext
  rw [cyclicShiftIdx_lastRay, cyclicShiftIdx_lastRay]
  exact hval_inv

private lemma mapList_affinePerm_conj_directedAutomorphism {m : ZMod p} (hm : m ≠ 0)
    (e : Fin (p - 1) → ZMod p) :
    mapList (affinePerm hm) * directedAutomorphism (lastRay p) e *
        (mapList (affinePerm hm))⁻¹ =
      directedAutomorphism (lastRay p) (fun i ↦ m * e ((affineIdxPerm hm)⁻¹ i)) := by
  set τ := affinePerm hm
  set f := mapList τ
  have hconj :
      f * directedAutomorphism (lastRay p) e * f⁻¹ =
        wreathMk 1 (fun x ↦
          f * (directedAutomorphism (lastRay p) e).restrictLetter (τ⁻¹ x) * f⁻¹) := by
    conv_lhs =>
      rw [← wreathMk_firstLevelPerm_restrictLetter (directedAutomorphism (lastRay p) e),
        firstLevelPerm_directedAutomorphism]
    rw [mapList_wreathMk_conj, mul_one, mul_inv_cancel]
  rw [eq_directedAutomorphism_iff]
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · rw [hconj, firstLevelPerm_wreathMk]
  · conv_lhs => rw [hconj]
    rw [restrictLetter_wreathMk, affinePerm_symm_lastRay hm,
      restrictLetter_directedAutomorphism_self]
  · rw [hconj, restrictLetter_wreathMk]
    have hx' : τ⁻¹ x ≠ lastRay p := fun h ↦ hx (by
      have := congrArg τ h
      rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply, affinePerm_lastRay hm] at this)
    rw [restrictLetter_directedAutomorphism_of_ne hx',
      mapList_affinePerm_conj_rootedCycleZMod hm, cyclicShiftIdx_affinePerm_symm hm hx]

/-- Diagonal permutation conjugation normalization for GGS-groups: every GGS-group with $e \ne 0$
is conjugate via `mapList τ` to a GGS-group `ggsGroup e'` with $e'_0 = 1$, preserving zero-sum,
constancy, and symmetry of the defining vector. -/
theorem exists_mapList_conj_ggsGroup_first_eq_one {e : Fin (p - 1) → ZMod p}
    (he : e ≠ 0) :
    ∃ (τ : Equiv.Perm (Fin p)) (e' : Fin (p - 1) → ZMod p),
      e' ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1 ∧
      (ggsGroup e).map (MulAut.conj (mapList τ)).toMonoidHom = ggsGroup e' ∧
      (∑ i : Fin (p - 1), e i = 0 ↔ ∑ i : Fin (p - 1), e' i = 0) ∧
      (IsConstantVec e ↔ IsConstantVec e') ∧
      (IsSymmetricVec e ↔ IsSymmetricVec e') := by
  have hex : ∃ k : Fin (p - 1), e k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hk_cast_ne : ((k.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hdvd
  let m : ZMod p := ((k.val + 1 : ℕ) : ZMod p)⁻¹
  have hm : m ≠ 0 := inv_ne_zero hk_cast_ne
  let e₁ : Fin (p - 1) → ZMod p := fun i ↦ m * e ((affineIdxPerm hm)⁻¹ i)
  have h0_idx : (affineIdxPerm hm)⁻¹ ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = k := by
    ext
    change (m⁻¹ * ((0 + 1 : ℕ) : ZMod p)).val - 1 = k.val
    simp only [m, inv_inv, zero_add, Nat.cast_one, mul_one, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show k.val + 1 < p by omega)]
    omega
  have he₁_zero : e₁ ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ ≠ 0 := by
    simp only [e₁, h0_idx]
    exact mul_ne_zero hm hk
  let s : ZMod p := (e₁ ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩)⁻¹
  have hs : s ≠ 0 := inv_ne_zero he₁_zero
  let e' : Fin (p - 1) → ZMod p := s • e₁
  have he'_zero : e' ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1 :=
    inv_mul_cancel₀ he₁_zero
  have hsm : s * m ≠ 0 := mul_ne_zero hs hm
  have he'_apply : ∀ i : Fin (p - 1), e' i = (s * m) * e ((affineIdxPerm hm)⁻¹ i) := fun i ↦ by
    simp [e', e₁, mul_assoc]
  refine ⟨affinePerm hm, e', he'_zero, ?_, ?_, ?_, ?_⟩
  · rw [ggsGroup_def, ggsGroup_def, MonoidHom.map_closure, Set.image_pair]
    have ha : (MulAut.conj (mapList (affinePerm hm))).toMonoidHom (rootedCycle p) =
        rootedCycleZMod m :=
      mapList_affinePerm_conj_rootedCycle hm
    have hc : (MulAut.conj (mapList (affinePerm hm))).toMonoidHom
        (directedAutomorphism (lastRay p) e) = directedAutomorphism (lastRay p) e₁ :=
      mapList_affinePerm_conj_directedAutomorphism hm e
    rw [ha, hc]
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · rw [rootedCycleZMod_def]
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl rfl)) m.val
      · have hc₁ : directedAutomorphism (lastRay p) e₁ =
            directedAutomorphism (lastRay p) e' ^ s⁻¹.val := by
          rw [← directedAutomorphism_smul]
          simp [e', inv_smul_smul₀ hs]
        rw [hc₁]
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr rfl)) s⁻¹.val
    · rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · have ha' : rootedCycle p = rootedCycleZMod m ^ m⁻¹.val := by
          rw [rootedCycleZMod_pow, ZMod.natCast_zmod_val, inv_mul_cancel₀ hm,
            rootedCycleZMod_one]
        rw [ha']
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl rfl)) m⁻¹.val
      · have hc' : directedAutomorphism (lastRay p) e' =
            directedAutomorphism (lastRay p) e₁ ^ s.val := by
          rw [← directedAutomorphism_smul]
        rw [hc']
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr rfl)) s.val
  · have hsum_eq : ∑ i : Fin (p - 1), e' i = (s * m) * ∑ i : Fin (p - 1), e i := by
      simp_rw [he'_apply, ← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (affineIdxPerm hm).symm e
    rw [hsum_eq, mul_eq_zero]
    simp [hsm]
  · constructor
    · intro h i j
      rw [he'_apply, he'_apply, h ((affineIdxPerm hm)⁻¹ i) ((affineIdxPerm hm)⁻¹ j)]
    · intro h i j
      have h' := h (affineIdxPerm hm i) (affineIdxPerm hm j)
      rw [he'_apply, he'_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h'
      exact mul_left_cancel₀ hsm h'
  · constructor
    · intro h i
      rw [he'_apply, he'_apply, affineIdxPerm_symm_rev hm i, h ((affineIdxPerm hm)⁻¹ i)]
    · intro h i
      have h' := h (affineIdxPerm hm i)
      have hinv : (affineIdxPerm hm)⁻¹ (affineIdxPerm hm i) = i := Equiv.symm_apply_apply _ _
      rw [he'_apply, he'_apply, affineIdxPerm_symm_rev hm] at h'
      simp only [hinv] at h'
      exact mul_left_cancel₀ hsm h'

/-- Conjugacy normalization for GGS-groups: every GGS-group with $e \ne 0$ is conjugate in
`TreeAut (Fin p)` to a GGS-group `ggsGroup e'` with $e'_0 = 1$, preserving zero-sum, constancy,
and symmetry of the defining vector. -/
theorem exists_conj_ggsGroup_first_eq_one {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) :
    ∃ (f : TreeAut (Fin p)) (e' : Fin (p - 1) → ZMod p),
      e' ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1 ∧
      (ggsGroup e).map (MulAut.conj f).toMonoidHom = ggsGroup e' ∧
      (∑ i : Fin (p - 1), e i = 0 ↔ ∑ i : Fin (p - 1), e' i = 0) ∧
      (IsConstantVec e ↔ IsConstantVec e') ∧
      (IsSymmetricVec e ↔ IsSymmetricVec e') := by
  obtain ⟨τ, e', h1, h2, h3, h4, h5⟩ := exists_mapList_conj_ggsGroup_first_eq_one he
  exact ⟨mapList τ, e', h1, h2, h3, h4, h5⟩

end AffineNormalization

/-! ### 4. Lower Central Series Generators and Torsion in $\gamma_2(G)/\gamma_3(G)$ -/

private lemma commutatorElement_pow_left_of_commute {G : Type*} [Group G] {x y : G}
    (h : Commute x ⁅x, y⁆) (n : ℕ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : Commute (x ^ n) ⁅x, y⁆ := h.pow_left n
    have hstep : ⁅x ^ (n + 1), y⁆ = (x ^ n * ⁅x, y⁆ * (x ^ n)⁻¹) * ⁅x ^ n, y⁆ := by
      simp only [commutatorElement_def, pow_succ]
      group
    rw [hstep, ih, hxn.eq, mul_inv_cancel_right, pow_succ']

private lemma commutatorElement_pow_right_of_commute {G : Type*} [Group G] {x y : G}
    (h : Commute y ⁅x, y⁆) (n : ℕ) :
    ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : Commute (y ^ n) ⁅x, y⁆ := h.pow_left n
    have hstep : ⁅x, y ^ (n + 1)⁆ = ⁅x, y ^ n⁆ * (y ^ n * ⁅x, y⁆ * (y ^ n)⁻¹) := by
      simp only [commutatorElement_def, pow_succ]
      group
    rw [hstep, ih, hyn.eq, mul_inv_cancel_right, pow_succ]

private lemma commute_of_commutatorElement_eq_one {G : Type*} [Group G] {x y : G}
    (h : ⁅x, y⁆ = 1) : Commute x y := by
  rw [commutatorElement_def] at h
  have h1 : x * y * x⁻¹ = y := eq_of_mul_inv_eq_one h
  exact eq_mul_of_mul_inv_eq h1

private lemma commutatorElement_eq_one_of_commute {G : Type*} [Group G] {x y : G}
    (h : Commute x y) : ⁅x, y⁆ = 1 := by
  rw [commutatorElement_def, h.eq]
  group

private lemma normal_subgroupOf_of_conj_mem {G : Type*} [Group G] {H N : Subgroup G}
    (hNnorm : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    (N.subgroupOf H).Normal :=
  ⟨fun ⟨n, _⟩ hn ⟨g, hg⟩ ↦ hNnorm g hg n hn⟩

section LowerCentralSeries

variable {p : ℕ} [Fact p.Prime]

private lemma commute_quotient_all_of_generators {e : Fin (p - 1) → ZMod p}
    {Q : Type*} [Group Q] (π : ggsGroup e →* Q) {z : Q}
    (ha : Commute z (π ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩))
    (hc : Commute z (π ⟨directedAutomorphism (lastRay p) e,
      directedAutomorphism_lastRay_mem_ggsGroup e⟩)) :
    ∀ g : ggsGroup e, Commute z (π g) := by
  intro ⟨g, hg⟩
  have hg' : g ∈ Subgroup.closure {rootedCycle p, directedAutomorphism (lastRay p) e} := hg
  refine Subgroup.closure_induction
    (p := fun g hg ↦ Commute z (π ⟨g, hg⟩)) ?_ ?_ ?_ ?_ hg'
  · rintro _ (rfl | rfl)
    · exact ha
    · exact hc
  · change Commute z (π 1)
    rw [map_one]
    exact Commute.one_right z
  · rintro g₁ g₂ hg₁ hg₂ ih₁ ih₂
    have hmul : (⟨g₁ * g₂, (ggsGroup e).mul_mem hg₁ hg₂⟩ : ggsGroup e) =
        ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
    rw [hmul, map_mul]
    exact ih₁.mul_right ih₂
  · rintro g₁ hg₁ ih₁
    have hinv : (⟨g₁⁻¹, (ggsGroup e).inv_mem hg₁⟩ : ggsGroup e) = ⟨g₁, hg₁⟩⁻¹ := rfl
    rw [hinv, map_inv]
    exact ih₁.inv_right

/-- Normal-closure criterion for $\gamma_2(G) = [G, G]$ of a GGS-group: any subgroup $N$
normalized by $G$ and containing $[a^\alpha, c]$ for some $\alpha \ne 0$ in $\mathbb{F}_p$
contains `(ggsGroup e).lowerCentralSeries 1`. -/
theorem lowerCentralSeries_one_ggsGroup_le_of_normal {e : Fin (p - 1) → ZMod p}
    {N : Subgroup (TreeAut (Fin p))}
    (hNnorm : ∀ g ∈ ggsGroup e, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    {α : ZMod p} (hα : α ≠ 0)
    (hcomm : ⁅rootedCycleZMod α, directedAutomorphism (lastRay p) e⁆ ∈ N) :
    (ggsGroup e).lowerCentralSeries 1 ≤ N := by
  let _ : (N.subgroupOf (ggsGroup e)).Normal := normal_subgroupOf_of_conj_mem hNnorm
  let Q := ggsGroup e ⧸ N.subgroupOf (ggsGroup e)
  let π : ggsGroup e →* Q := QuotientGroup.mk' (N.subgroupOf (ggsGroup e))
  let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
  let cG : ggsGroup e :=
    ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
  have hker : ∀ g : ggsGroup e, π g = 1 ↔ (g : TreeAut (Fin p)) ∈ N := fun g ↦ by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', Subgroup.mem_subgroupOf]
  have hcommQ : Commute (π aG ^ α.val) (π cG) := by
    apply commute_of_commutatorElement_eq_one
    rw [← map_pow, ← map_commutatorElement]
    refine (hker _).mpr ?_
    change ⁅rootedCycle p ^ α.val, directedAutomorphism (lastRay p) e⁆ ∈ N
    rwa [← rootedCycleZMod_def]
  have ha_eq : (π aG ^ α.val) ^ α⁻¹.val = π aG := by
    rw [← map_pow, ← map_pow]
    congr 1
    apply Subtype.ext
    change (rootedCycle p ^ α.val) ^ α⁻¹.val = rootedCycle p
    rw [← rootedCycleZMod_def, rootedCycleZMod_pow, ZMod.natCast_zmod_val,
      inv_mul_cancel₀ hα, rootedCycleZMod_one]
  have hac : Commute (π aG) (π cG) := by
    rw [← ha_eq]
    exact hcommQ.pow_left α⁻¹.val
  have hall_a : ∀ g : ggsGroup e, Commute (π aG) (π g) :=
    commute_quotient_all_of_generators π (Commute.refl _) hac
  have hall_c : ∀ g : ggsGroup e, Commute (π cG) (π g) :=
    commute_quotient_all_of_generators π hac.symm (Commute.refl _)
  have hall : ∀ u v : ggsGroup e, Commute (π u) (π v) := fun u v ↦
    (commute_quotient_all_of_generators π (hall_a v).symm (hall_c v).symm u).symm
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_def,
    Subgroup.closure_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 : π ⁅(⟨x, hx⟩ : ggsGroup e), ⟨y, hy⟩⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_of_commute (hall ⟨x, hx⟩ ⟨y, hy⟩)
  exact (hker _).mp h1

/-- Normal-closure criterion for $\gamma_3(G) = [\gamma_2(G), G]$ of a GGS-group: any subgroup
$N$ normalized by $G$ and containing $[[c, a^\alpha], a]$ and $[[c, a^\alpha], c]$ for some
$\alpha \ne 0$ in $\mathbb{F}_p$ contains `(ggsGroup e).lowerCentralSeries 2`. -/
theorem lowerCentralSeries_two_ggsGroup_le_of_normal {e : Fin (p - 1) → ZMod p}
    {N : Subgroup (TreeAut (Fin p))}
    (hNnorm : ∀ g ∈ ggsGroup e, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    {α : ZMod p} (hα : α ≠ 0)
    (hca : ⁅⁅directedAutomorphism (lastRay p) e, rootedCycleZMod α⁆, rootedCycle p⁆ ∈ N)
    (hcc : ⁅⁅directedAutomorphism (lastRay p) e, rootedCycleZMod α⁆,
      directedAutomorphism (lastRay p) e⁆ ∈ N) :
    (ggsGroup e).lowerCentralSeries 2 ≤ N := by
  let _ : (N.subgroupOf (ggsGroup e)).Normal := normal_subgroupOf_of_conj_mem hNnorm
  let Q := ggsGroup e ⧸ N.subgroupOf (ggsGroup e)
  let π : ggsGroup e →* Q := QuotientGroup.mk' (N.subgroupOf (ggsGroup e))
  let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
  let cG : ggsGroup e :=
    ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
  have hker : ∀ g : ggsGroup e, π g = 1 ↔ (g : TreeAut (Fin p)) ∈ N := fun g ↦ by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', Subgroup.mem_subgroupOf]
  let z : Q := ⁅π cG, π aG ^ α.val⁆
  have hza : Commute z (π aG) := by
    apply commute_of_commutatorElement_eq_one
    change ⁅⁅π cG, π aG ^ α.val⁆, π aG⁆ = 1
    rw [← map_pow, ← map_commutatorElement, ← map_commutatorElement]
    refine (hker _).mpr ?_
    change ⁅⁅directedAutomorphism (lastRay p) e, rootedCycle p ^ α.val⁆, rootedCycle p⁆ ∈ N
    rwa [← rootedCycleZMod_def]
  have hzc : Commute z (π cG) := by
    apply commute_of_commutatorElement_eq_one
    change ⁅⁅π cG, π aG ^ α.val⁆, π cG⁆ = 1
    rw [← map_pow, ← map_commutatorElement, ← map_commutatorElement]
    refine (hker _).mpr ?_
    change ⁅⁅directedAutomorphism (lastRay p) e, rootedCycle p ^ α.val⁆,
      directedAutomorphism (lastRay p) e⁆ ∈ N
    rwa [← rootedCycleZMod_def]
  have hz_all : ∀ g : ggsGroup e, Commute z (π g) :=
    commute_quotient_all_of_generators π hza hzc
  have hca_eq : ⁅π cG, π aG⁆ = z ^ α⁻¹.val := by
    have ha_eq : (π aG ^ α.val) ^ α⁻¹.val = π aG := by
      rw [← map_pow, ← map_pow]
      congr 1
      apply Subtype.ext
      change (rootedCycle p ^ α.val) ^ α⁻¹.val = rootedCycle p
      rw [← rootedCycleZMod_def, rootedCycleZMod_pow, ZMod.natCast_zmod_val,
        inv_mul_cancel₀ hα, rootedCycleZMod_one]
    have hcomm_za : Commute (π aG ^ α.val) z := (hza.pow_right α.val).symm
    conv_lhs => rw [← ha_eq]
    exact commutatorElement_pow_right_of_commute hcomm_za α⁻¹.val
  have hac_center : ⁅π aG, π cG⁆ ∈ Subgroup.center Q := by
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf (ggsGroup e)) q
    have hinv : ⁅π aG, π cG⁆ = ⁅π cG, π aG⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [hinv, hca_eq]
    exact ((hz_all g).pow_left α⁻¹.val).inv_left.symm
  let M : Subgroup (TreeAut (Fin p)) := ((Subgroup.center Q).comap π).map (ggsGroup e).subtype
  have hMnorm : ∀ g ∈ ggsGroup e, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
    intro g hg n hn
    obtain ⟨⟨x, hx⟩, hxM, rfl⟩ := hn
    refine ⟨⟨g * x * g⁻¹, (ggsGroup e).mul_mem ((ggsGroup e).mul_mem hg hx)
      ((ggsGroup e).inv_mem hg)⟩, ?_, rfl⟩
    change π (⟨g, hg⟩ * ⟨x, hx⟩ * ⟨g, hg⟩⁻¹) ∈ Subgroup.center Q
    rw [map_mul, map_mul, map_inv]
    have hcomm : π ⟨g, hg⟩ * π ⟨x, hx⟩ = π ⟨x, hx⟩ * π ⟨g, hg⟩ :=
      Subgroup.mem_center_iff.mp hxM (π ⟨g, hg⟩)
    rw [hcomm, mul_inv_cancel_right]
    exact hxM
  have hM_comm : ⁅rootedCycleZMod (1 : ZMod p), directedAutomorphism (lastRay p) e⁆ ∈ M := by
    refine ⟨⁅aG, cG⁆, ?_, by simp [aG, cG]⟩
    change π ⁅aG, cG⁆ ∈ Subgroup.center Q
    rw [map_commutatorElement]
    exact hac_center
  have hlcs1_le : (ggsGroup e).lowerCentralSeries 1 ≤ M :=
    lowerCentralSeries_one_ggsGroup_le_of_normal hMnorm one_ne_zero hM_comm
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def,
    Subgroup.closure_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hxM : x ∈ M := hlcs1_le hx
  obtain ⟨⟨x', hx'⟩, hx'M, rfl⟩ := hxM
  have hcomm_xy : Commute (π ⟨x', hx'⟩) (π ⟨y, hy⟩) :=
    (Subgroup.mem_center_iff.mp hx'M (π ⟨y, hy⟩)).symm
  have h1 : π ⁅(⟨x', hx'⟩ : ggsGroup e), ⟨y, hy⟩⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_of_commute hcomm_xy
  exact (hker _).mp h1

/-- In every GGS-group $G = \langle a, c \rangle$, the $p$-th power of $[a, c]$ lies in
$\gamma_3(G) = G.\mathrm{lowerCentralSeries}\,2$. -/
theorem commutatorElement_rootedCycle_directedAutomorphism_pow_mem_lcs_two
    (e : Fin (p - 1) → ZMod p) :
    ⁅rootedCycle p, directedAutomorphism (lastRay p) e⁆ ^ p ∈
      (ggsGroup e).lowerCentralSeries 2 := by
  let L2 := (ggsGroup e).lowerCentralSeries 2
  have hL2_norm : ∀ g ∈ ggsGroup e, ∀ n ∈ L2, g * n * g⁻¹ ∈ L2 := fun g hg n hn ↦ by
    have hnorm : g ∈ Subgroup.normalizer (L2 : Set (TreeAut (Fin p))) :=
      Subgroup.self_le_normalizer_lowerCentralSeries (ggsGroup e) 2 hg
    exact (Subgroup.mem_normalizer_iff.mp hnorm n).mp hn
  let _ : (L2.subgroupOf (ggsGroup e)).Normal := normal_subgroupOf_of_conj_mem hL2_norm
  let Q := ggsGroup e ⧸ L2.subgroupOf (ggsGroup e)
  let π : ggsGroup e →* Q := QuotientGroup.mk' (L2.subgroupOf (ggsGroup e))
  let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
  let cG : ggsGroup e :=
    ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
  have hker : ∀ g : ggsGroup e, π g = 1 ↔ (g : TreeAut (Fin p)) ∈ L2 := fun g ↦ by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', Subgroup.mem_subgroupOf]
  have hcomm_mem : ⁅aG, cG⁆.1 ∈ (ggsGroup e).lowerCentralSeries 1 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator aG.2 cG.2
  have hcomm2_mem : ⁅⁅aG, cG⁆, aG⁆.1 ∈ L2 := by
    change ⁅⁅aG.1, cG.1⁆, aG.1⁆ ∈ (ggsGroup e).lowerCentralSeries 2
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hcomm_mem aG.2
  have hcommQ : Commute (π aG) ⁅π aG, π cG⁆ := by
    apply (commute_of_commutatorElement_eq_one ?_).symm
    rw [← map_commutatorElement, ← map_commutatorElement]
    exact (hker _).mpr hcomm2_mem
  have hpow_a : π aG ^ p = 1 := by
    rw [← map_pow]
    have hap : aG ^ p = 1 := Subtype.ext (rootedCycle_pow_self (p := p))
    rw [hap, map_one]
  have h1 : π (⁅aG, cG⁆ ^ p) = 1 := by
    rw [map_pow, map_commutatorElement, ← commutatorElement_pow_left_of_commute hcommQ p,
      hpow_a, commutatorElement_one_left]
  exact (hker _).mp h1

/-- Every lower central series subgroup `(ggsGroup e).lowerCentralSeries k` is contained in
`ggsGroup e`. -/
theorem lowerCentralSeries_ggsGroup_le (k : ℕ) (e : Fin (p - 1) → ZMod p) :
    (ggsGroup e).lowerCentralSeries k ≤ ggsGroup e :=
  (ggsGroup e).lowerCentralSeries_antitone (Nat.zero_le k) |>.trans
    (Subgroup.lowerCentralSeries_zero (ggsGroup e)).le

/-- The third lower central series term $\gamma_3(G) = G.\mathrm{lowerCentralSeries}\,2$ viewed
as a normal subgroup of `ggsGroup e`. -/
@[expose] def ggsLcsTwoSubgroup (e : Fin (p - 1) → ZMod p) : Subgroup (ggsGroup e) :=
  ((ggsGroup e).lowerCentralSeries 2).subgroupOf (ggsGroup e)

/-- Definitional unfolding of `ggsLcsTwoSubgroup e`. -/
theorem ggsLcsTwoSubgroup_def (e : Fin (p - 1) → ZMod p) :
    ggsLcsTwoSubgroup e = ((ggsGroup e).lowerCentralSeries 2).subgroupOf (ggsGroup e) := rfl

@[simp, grind =]
theorem mem_ggsLcsTwoSubgroup_iff {e : Fin (p - 1) → ZMod p} {g : ggsGroup e} :
    g ∈ ggsLcsTwoSubgroup e ↔ (g : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 2 :=
  Iff.rfl

instance instNormalGgsLcsTwoSubgroup (e : Fin (p - 1) → ZMod p) :
    (ggsLcsTwoSubgroup e).Normal :=
  normal_subgroupOf_of_conj_mem fun _ hg n hn ↦
    (Subgroup.mem_normalizer_iff.mp
      (Subgroup.self_le_normalizer_lowerCentralSeries (ggsGroup e) 2 hg) n).mp hn

/-- Canonical quotient projection $G \twoheadrightarrow G / \gamma_3(G)$ for a GGS-group
$G = \mathrm{ggsGroup}\,e$. -/
@[expose] noncomputable def ggsLcsTwoMk (e : Fin (p - 1) → ZMod p) :
    ggsGroup e →* ggsGroup e ⧸ ggsLcsTwoSubgroup e :=
  QuotientGroup.mk' (ggsLcsTwoSubgroup e)

/-- Definitional unfolding of `ggsLcsTwoMk e`. -/
theorem ggsLcsTwoMk_def (e : Fin (p - 1) → ZMod p) :
    ggsLcsTwoMk e = QuotientGroup.mk' (ggsLcsTwoSubgroup e) := rfl

@[simp]
theorem ggsLcsTwoMk_surjective (e : Fin (p - 1) → ZMod p) :
    Function.Surjective (ggsLcsTwoMk e) :=
  QuotientGroup.mk'_surjective (ggsLcsTwoSubgroup e)

@[simp, grind =]
theorem ggsLcsTwoMk_eq_one_iff {e : Fin (p - 1) → ZMod p} {g : ggsGroup e} :
    ggsLcsTwoMk e g = 1 ↔ (g : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 2 := by
  rw [ggsLcsTwoMk_def, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', mem_ggsLcsTwoSubgroup_iff]

/-- Every element of $\gamma_2(G)$ maps into the center of $G / \gamma_3(G)$. -/
theorem ggsLcsTwoMk_mem_center_of_mem_lcs_one {e : Fin (p - 1) → ZMod p} {u : ggsGroup e}
    (hu : (u : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 1) :
    ggsLcsTwoMk e u ∈ Subgroup.center (ggsGroup e ⧸ ggsLcsTwoSubgroup e) := by
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨g, rfl⟩ := ggsLcsTwoMk_surjective e q
  have hcomm : ⁅g, u⁆.1 ∈ (ggsGroup e).lowerCentralSeries 2 := by
    change ⁅g.1, u.1⁆ ∈ (ggsGroup e).lowerCentralSeries 2
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ]
    have hinv : ⁅g.1, u.1⁆ = ⁅u.1, g.1⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [hinv]
    exact ((ggsGroup e).lowerCentralSeries 2).inv_mem
      (Subgroup.commutator_mem_commutator hu g.2)
  have h1 : ⁅ggsLcsTwoMk e g, ggsLcsTwoMk e u⁆ = 1 := by
    rw [← map_commutatorElement, ggsLcsTwoMk_eq_one_iff]
    exact hcomm
  exact (commute_of_commutatorElement_eq_one h1).eq

/-- Every commutator in $G / \gamma_3(G)$ is central. -/
theorem ggsLcsTwoMk_commutator_mem_center {e : Fin (p - 1) → ZMod p} (x y : ggsGroup e) :
    ggsLcsTwoMk e ⁅x, y⁆ ∈ Subgroup.center (ggsGroup e ⧸ ggsLcsTwoSubgroup e) := by
  apply ggsLcsTwoMk_mem_center_of_mem_lcs_one
  change ⁅x.1, y.1⁆ ∈ (ggsGroup e).lowerCentralSeries 1
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
  exact Subgroup.commutator_mem_commutator x.2 y.2

/-- Conjugation by any element of $G$ acts trivially on $\gamma_2(G) / \gamma_3(G)$. -/
theorem ggsLcsTwoMk_conj_eq_of_mem_lcs_one {e : Fin (p - 1) → ZMod p} (g : ggsGroup e)
    {u : ggsGroup e} (hu : (u : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 1) :
    ggsLcsTwoMk e (g * u * g⁻¹) = ggsLcsTwoMk e u := by
  have hc : Commute (ggsLcsTwoMk e u) (ggsLcsTwoMk e g) :=
    (Subgroup.mem_center_iff.mp (ggsLcsTwoMk_mem_center_of_mem_lcs_one hu) (ggsLcsTwoMk e g)).symm
  rw [map_mul, map_mul, map_inv, ← hc.eq, mul_inv_cancel_right]

/-- In a group $Q$, if $[y, z]$ and $[x, z]$ lie in $Z(Q)$, then $[x y, z] = [x, z] [y, z]$. -/
theorem commutatorElement_mul_left_of_mem_center {Q : Type*} [Group Q] {x y z : Q}
    (hxz : ⁅x, z⁆ ∈ Subgroup.center Q) (hyz : ⁅y, z⁆ ∈ Subgroup.center Q) :
    ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have hyz_x : x * ⁅y, z⁆ = ⁅y, z⁆ * x := Subgroup.mem_center_iff.mp hyz x
  have hcomm : ⁅y, z⁆ * ⁅x, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ :=
    Subgroup.mem_center_iff.mp hxz ⁅y, z⁆
  calc
    ⁅x * y, z⁆ = x * ⁅y, z⁆ * (z * x⁻¹ * z⁻¹) := by
      simp only [commutatorElement_def]
      group
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by
      rw [hyz_x]
      simp only [commutatorElement_def, mul_assoc]
    _ = ⁅x, z⁆ * ⁅y, z⁆ := hcomm

/-- In a group $Q$, if $[x, z] \in Z(Q)$, then $[x, y z] = [x, y] [x, z]$. -/
theorem commutatorElement_mul_right_of_mem_center {Q : Type*} [Group Q] {x y z : Q}
    (hxz : ⁅x, z⁆ ∈ Subgroup.center Q) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have hxz_y : y * ⁅x, z⁆ = ⁅x, z⁆ * y := Subgroup.mem_center_iff.mp hxz y
  calc
    ⁅x, y * z⁆ = x * y * x⁻¹ * y⁻¹ * (y * ⁅x, z⁆ * y⁻¹) := by
      simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
      group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by
      rw [hxz_y, mul_inv_cancel_right]
      simp only [commutatorElement_def, mul_assoc]

/-- In a group $Q$, if $[x, z] \in Z(Q)$ and $[x^{-1}, z] \in Z(Q)$, then
$[x^{-1}, z] = [x, z]^{-1}$. -/
theorem commutatorElement_inv_left_of_mem_center {Q : Type*} [Group Q] {x z : Q}
    (hxz : ⁅x, z⁆ ∈ Subgroup.center Q) (hxiz : ⁅x⁻¹, z⁆ ∈ Subgroup.center Q) :
    ⁅x⁻¹, z⁆ = ⁅x, z⁆⁻¹ := by
  have h1 : ⁅x, z⁆ * ⁅x⁻¹, z⁆ = 1 := by
    rw [← commutatorElement_mul_left_of_mem_center hxz hxiz, mul_inv_cancel,
      commutatorElement_one_left]
  exact eq_inv_of_mul_eq_one_right h1

/-- In a group $Q$, if $[x, z^{-1}] \in Z(Q)$, then $[x, z^{-1}] = [x, z]^{-1}$. -/
theorem commutatorElement_inv_right_of_mem_center {Q : Type*} [Group Q] {x z : Q}
    (hxzi : ⁅x, z⁻¹⁆ ∈ Subgroup.center Q) :
    ⁅x, z⁻¹⁆ = ⁅x, z⁆⁻¹ := by
  have h1 : ⁅x, z⁆ * ⁅x, z⁻¹⁆ = 1 := by
    rw [← commutatorElement_mul_right_of_mem_center hxzi, mul_inv_cancel,
      commutatorElement_one_right]
  exact eq_inv_of_mul_eq_one_right h1

/-- In a group $Q$, if $[x, z] \in Z(Q)$ and $[x^{-1}, z] \in Z(Q)$, then
$[x^k, z] = [x, z]^k$ for every $k \in \mathbb{Z}$. -/
theorem commutatorElement_zpow_left_of_mem_center {Q : Type*} [Group Q] {x z : Q}
    (hxz : ⁅x, z⁆ ∈ Subgroup.center Q) (hxiz : ⁅x⁻¹, z⁆ ∈ Subgroup.center Q) (k : ℤ) :
    ⁅x ^ k, z⁆ = ⁅x, z⁆ ^ k := by
  have hcomm : Commute x ⁅x, z⁆ := Subgroup.mem_center_iff.mp hxz x
  have hcomm_inv : Commute x⁻¹ ⁅x⁻¹, z⁆ := Subgroup.mem_center_iff.mp hxiz x⁻¹
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact commutatorElement_pow_left_of_commute hcomm n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, commutatorElement_pow_left_of_commute hcomm_inv,
      commutatorElement_inv_left_of_mem_center hxz hxiz, inv_pow]

/-- In a group $Q$, if $[x, z] \in Z(Q)$ and $[x, z^{-1}] \in Z(Q)$, then
$[x, z^k] = [x, z]^k$ for every $k \in \mathbb{Z}$. -/
theorem commutatorElement_zpow_right_of_mem_center {Q : Type*} [Group Q] {x z : Q}
    (hxz : ⁅x, z⁆ ∈ Subgroup.center Q) (hxzi : ⁅x, z⁻¹⁆ ∈ Subgroup.center Q) (k : ℤ) :
    ⁅x, z ^ k⁆ = ⁅x, z⁆ ^ k := by
  have hcomm : Commute z ⁅x, z⁆ := Subgroup.mem_center_iff.mp hxz z
  have hcomm_inv : Commute z⁻¹ ⁅x, z⁻¹⁆ := Subgroup.mem_center_iff.mp hxzi z⁻¹
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact commutatorElement_pow_right_of_commute hcomm n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, commutatorElement_pow_right_of_commute hcomm_inv,
      commutatorElement_inv_right_of_mem_center hxzi, inv_pow]

/-- In $G / \gamma_3(G)$, $[a, c_j] \equiv [a, c]$ for every $j \in \mathbb{Z}$. -/
theorem ggsLcsTwoMk_commutator_rootedCycle_ggsConj (e : Fin (p - 1) → ZMod p) (j : ℤ) :
    ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨ggsConj e j, ggsConj_mem_ggsGroup e j⟩⁆ =
      ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆ := by
  let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
  let cG : ggsGroup e :=
    ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
  let ajG : ggsGroup e := aG ^ j
  have hcomm_eq :
      ⁅aG, (⟨ggsConj e j, ggsConj_mem_ggsGroup e j⟩ : ggsGroup e)⁆ =
        ajG * ⁅aG, cG⁆ * ajG⁻¹ := by
    apply Subtype.ext
    change ⁅rootedCycle p, ggsConj e j⁆ =
      rootedCycle p ^ j * ⁅rootedCycle p, directedAutomorphism (lastRay p) e⁆ *
        (rootedCycle p ^ j)⁻¹
    rw [ggsConj_def, commutatorElement_def, commutatorElement_def]
    have hcomm_a : rootedCycle p * rootedCycle p ^ j = rootedCycle p ^ j * rootedCycle p := by
      rw [← zpow_one_add, ← zpow_add_one, add_comm]
    have hcomm_ainv :
        (rootedCycle p)⁻¹ * rootedCycle p ^ j = rootedCycle p ^ j * (rootedCycle p)⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
    calc
      rootedCycle p * (rootedCycle p ^ j * directedAutomorphism (lastRay p) e *
          (rootedCycle p ^ j)⁻¹) * (rootedCycle p)⁻¹ *
          (rootedCycle p ^ j * directedAutomorphism (lastRay p) e * (rootedCycle p ^ j)⁻¹)⁻¹
          = (rootedCycle p * rootedCycle p ^ j) * directedAutomorphism (lastRay p) e *
              (rootedCycle p ^ j)⁻¹ * ((rootedCycle p)⁻¹ * rootedCycle p ^ j) *
              (directedAutomorphism (lastRay p) e)⁻¹ * (rootedCycle p ^ j)⁻¹ := by
            simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = (rootedCycle p ^ j * rootedCycle p) * directedAutomorphism (lastRay p) e *
            (rootedCycle p ^ j)⁻¹ * (rootedCycle p ^ j * (rootedCycle p)⁻¹) *
            (directedAutomorphism (lastRay p) e)⁻¹ * (rootedCycle p ^ j)⁻¹ := by
          rw [hcomm_a, hcomm_ainv]
      _ = rootedCycle p ^ j * (rootedCycle p * directedAutomorphism (lastRay p) e *
            (rootedCycle p)⁻¹ * (directedAutomorphism (lastRay p) e)⁻¹) *
            (rootedCycle p ^ j)⁻¹ := by
          group
  rw [hcomm_eq]
  apply ggsLcsTwoMk_conj_eq_of_mem_lcs_one
  change ⁅aG.1, cG.1⁆ ∈ (ggsGroup e).lowerCentralSeries 1
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
  exact Subgroup.commutator_mem_commutator aG.2 cG.2

/-- In $G / \gamma_3(G)$, $[c_j, a] \equiv [c, a]$ for every $j \in \mathbb{Z}$. -/
theorem ggsLcsTwoMk_commutator_ggsConj_rootedCycle (e : Fin (p - 1) → ZMod p) (j : ℤ) :
    ggsLcsTwoMk e
        ⁅(⟨ggsConj e j, ggsConj_mem_ggsGroup e j⟩ : ggsGroup e),
          ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩⁆ =
      ggsLcsTwoMk e
        ⁅(⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩⁆ := by
  have h := congrArg Inv.inv (ggsLcsTwoMk_commutator_rootedCycle_ggsConj e j)
  rwa [← map_inv, ← map_inv, commutatorElement_inv, commutatorElement_inv] at h

/-- In $G / \gamma_3(G)$, the image of $[a, c]$ has $p$-th power equal to $1$. -/
theorem ggsLcsTwoMk_commutator_rootedCycle_directedAutomorphism_pow_self
    (e : Fin (p - 1) → ZMod p) :
    (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ p = 1 := by
  rw [← map_pow, ggsLcsTwoMk_eq_one_iff]
  exact commutatorElement_rootedCycle_directedAutomorphism_pow_mem_lcs_two e

/-- For any integer $k \in \mathbb{Z}$, the $k$-th power of $[a, c]$ in $G / \gamma_3(G)$ depends
only on $k \bmod p$. -/
theorem ggsLcsTwoMk_commutator_rootedCycle_directedAutomorphism_zpow_zmod
    (e : Fin (p - 1) → ZMod p) (k : ℤ) :
    (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ k =
      (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ (k : ZMod p).val := by
  set x := ggsLcsTwoMk e
    ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
      ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆
  have hxp : x ^ p = 1 :=
    ggsLcsTwoMk_commutator_rootedCycle_directedAutomorphism_pow_self e
  have hval : ((k : ZMod p).val : ℤ) = k % p := ZMod.val_intCast k
  have hdiv : (p : ℤ) * (k / p) + (k % p) = k := Int.mul_ediv_add_emod k p
  calc
    x ^ k = x ^ ((p : ℤ) * (k / p) + (k % p)) := by rw [hdiv]
    _ = (x ^ (p : ℤ)) ^ (k / p) * x ^ (k % p) := by rw [zpow_add, zpow_mul]
    _ = x ^ (k % p) := by rw [zpow_natCast, hxp, one_zpow, one_mul]
    _ = x ^ ((k : ZMod p).val : ℤ) := by rw [← hval]
    _ = x ^ (k : ZMod p).val := zpow_natCast x (k : ZMod p).val

end LowerCentralSeries

end Papers.arxiv_2403_13715
