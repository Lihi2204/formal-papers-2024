module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02526.LowerCentralCongruences

import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Cultural Characterization of Subgroups of $\mathscr{N}$ and Lower Central Congruences

This module formalizes §§8–9 (Lemma 8.1 and Theorem 9.1) of Part II of S. S. Podkorytov,
*Homotopy similarity of maps. Maps of the circle* (`arXiv:2406.02526`), under standard Lean axioms.

## Main declarations

- `malcevSubgroupStepExp`: nonnegative integer exponent $d_j \ge 0$ generating the image of
  $\mathscr{N}^j \cap K$ in $\mathscr{N}^j / \mathscr{N}^{j+1}$ relative to $\bar{b}_j$
  (`exists_mem_malcevFiltration_inf_iff_dvd`).
- `exists_malcevTailSubgroup_culturalMorphism`, `exists_malcevSubgroup_culturalMorphism`,
  `malcevCoord_mem_iff_culturalMorphism`: cultural characterization of $\beta^{-1}(K) \subseteq
  \mathbb{Q}^q$ as $f^{-1}(d_0 \mathbb{Z} \times \cdots \times d_{q-1} \mathbb{Z})$.
- `exists_lowerCentralSeries_poly_congruences`: description of
  $\{x \in \mathbb{Z}^n \mid g_0^{x_0} \cdots g_{n-1}^{x_{n-1}} \in \gamma^{r+1} G\}$ by rational
  polynomial congruences $P_j(x) \in d_j \mathbb{Z}$ of total degree at most $r$.

## Source correspondence

- §8 (lines 1646–1877 of `sim-1.tex`): Lemma 8.1 (`malcevSubgroupStepExp`,
  `exists_malcevTailSubgroup_culturalMorphism`, `exists_malcevSubgroup_culturalMorphism`).
- §9 (lines 1881–1971 of `sim-1.tex`): Theorem 9.1 (`exists_lowerCentralSeries_poly_congruences`).

## Formalization Notes

None.
-/

public section

open Subgroup

namespace Papers.arxiv_2406_02526

/-! ### 1. Step Exponents and Cultural View of a Subgroup of $\mathscr{N}$ (§8, Lemma 8.1) -/

section Lemma81

private lemma malcevTailWeights_apply (n r j : ℕ) (i : Fin (malcevRank n r - j)) :
    malcevTailWeights n r j i = malcevWeight n r ⟨j + i.val, by omega⟩ := rfl

private lemma malcevHead_apply {n r j : ℕ} (hj : j < malcevRank n r)
    (x : Fin (malcevRank n r - j) → ℚ) :
    malcevHead hj x = x ⟨0, Nat.sub_pos_of_lt hj⟩ := rfl

private lemma malcevTail_apply {n r j : ℕ} (x : Fin (malcevRank n r - j) → ℚ)
    (i : Fin (malcevRank n r - (j + 1))) :
    malcevTail x i = x ⟨i.val + 1, by omega⟩ := rfl

private lemma malcevIntTail_apply {n r j : ℕ} (x : Fin (malcevRank n r - j) → ℤ)
    (i : Fin (malcevRank n r - (j + 1))) :
    malcevIntTail x i = x ⟨i.val + 1, by omega⟩ := rfl

private lemma malcevCoord_eq_tailCoord_zero (n r : ℕ) (z : Fin (malcevRank n r) → ℤ) :
    malcevCoord n r z = malcevTailCoord n r 0 z := rfl

private lemma intToRatVec_injective {m : ℕ} :
    Function.Injective (intToRatVec : (Fin m → ℤ) → (Fin m → ℚ)) := by
  intro x y hxy
  ext i
  exact Int.cast_injective (by simpa only [intToRatVec_apply] using congrFun hxy i)

/-- Unique step coordinate $z \in \mathbb{Z}$ such that $b_j^{-z} h \in \mathscr{N}^{j+1}$ for
$h \in \mathscr{N}^j$. -/
private noncomputable def malcevStepCoord {n r : ℕ} (j : Fin (malcevRank n r))
    (h : ↥(malcevFiltration n r j.val)) : ℤ :=
  Classical.choose (malcevFiltration_succ_step_coord j h.2)

private lemma malcevStepCoord_spec {n r : ℕ} (j : Fin (malcevRank n r))
    (h : ↥(malcevFiltration n r j.val)) :
    (malcevBasisElem n r j ^ malcevStepCoord j h)⁻¹ * h.1 ∈ malcevFiltration n r (j.val + 1) :=
  (Classical.choose_spec (malcevFiltration_succ_step_coord j h.2)).1

private lemma malcevStepCoord_eq_iff {n r : ℕ} (j : Fin (malcevRank n r))
    (h : ↥(malcevFiltration n r j.val)) (z : ℤ) :
    malcevStepCoord j h = z ↔
      (malcevBasisElem n r j ^ z)⁻¹ * h.1 ∈ malcevFiltration n r (j.val + 1) :=
  ⟨fun heq ↦ heq ▸ malcevStepCoord_spec j h,
    fun hz ↦ ((Classical.choose_spec (malcevFiltration_succ_step_coord j h.2)).2 z hz).symm⟩

private lemma malcevStepCoord_eq_zero_iff {n r : ℕ} (j : Fin (malcevRank n r))
    (h : ↥(malcevFiltration n r j.val)) :
    malcevStepCoord j h = 0 ↔ h.1 ∈ malcevFiltration n r (j.val + 1) := by
  rw [malcevStepCoord_eq_iff, zpow_zero, inv_one, one_mul]

private lemma malcevStepCoord_one {n r : ℕ} (j : Fin (malcevRank n r)) :
    malcevStepCoord j 1 = 0 :=
  (malcevStepCoord_eq_zero_iff j 1).mpr (one_mem _)

private lemma malcevStepCoord_mul {n r : ℕ} (j : Fin (malcevRank n r))
    (h₁ h₂ : ↥(malcevFiltration n r j.val)) :
    malcevStepCoord j (h₁ * h₂) = malcevStepCoord j h₁ + malcevStepCoord j h₂ := by
  rw [malcevStepCoord_eq_iff]
  let b := malcevBasisElem n r j
  let z₁ := malcevStepCoord j h₁
  let z₂ := malcevStepCoord j h₂
  have hm₁ : (b ^ z₁)⁻¹ * h₁.1 ∈ malcevFiltration n r (j.val + 1) := malcevStepCoord_spec j h₁
  have hm₂ : (b ^ z₂)⁻¹ * h₂.1 ∈ malcevFiltration n r (j.val + 1) := malcevStepCoord_spec j h₂
  have hid : (b ^ (z₁ + z₂))⁻¹ * (h₁ * h₂).1 =
      (b ^ z₂)⁻¹ * ((b ^ z₁)⁻¹ * h₁.1) * ((b ^ z₂)⁻¹)⁻¹ * ((b ^ z₂)⁻¹ * h₂.1) := by
    rw [Subgroup.coe_mul, zpow_add, mul_inv_rev, inv_inv]
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [hid]
  exact mul_mem ((instNormalMalcevFiltration n r (j.val + 1)).conj_mem _ hm₁ (b ^ z₂)⁻¹) hm₂

private noncomputable def malcevStepHom {n r : ℕ} (j : Fin (malcevRank n r)) :
    ↥(malcevFiltration n r j.val) →* Multiplicative ℤ where
  toFun h := Multiplicative.ofAdd (malcevStepCoord j h)
  map_one' := by rw [malcevStepCoord_one, ofAdd_zero]
  map_mul' h₁ h₂ := by rw [malcevStepCoord_mul, ofAdd_add]

private lemma malcevStepCoord_zpow {n r : ℕ} (j : Fin (malcevRank n r))
    (h : ↥(malcevFiltration n r j.val)) (m : ℤ) :
    malcevStepCoord j (h ^ m) = m * malcevStepCoord j h := by
  have hm := congrArg Multiplicative.toAdd ((malcevStepHom j).map_zpow h m)
  simpa only [malcevStepHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_zpow,
    smul_eq_mul] using hm

private lemma malcevStepCoord_malcevTailCoord {n r j : ℕ} (hj : j < malcevRank n r)
    (x : Fin (malcevRank n r - j) → ℤ) :
    malcevStepCoord ⟨j, hj⟩ ⟨malcevTailCoord n r j x, malcevTailCoord_mem n r j x⟩ =
      x ⟨0, Nat.sub_pos_of_lt hj⟩ := by
  rw [malcevStepCoord_eq_iff]
  change (malcevBasisElem n r ⟨j, hj⟩ ^ x ⟨0, Nat.sub_pos_of_lt hj⟩)⁻¹ *
      malcevTailCoord n r j x ∈ malcevFiltration n r (j + 1)
  rw [malcevTailCoord_eq_mul_succ hj x, inv_mul_cancel_left]
  exact malcevTailCoord_mem n r (j + 1) _

private lemma malcevTailMul_zero {n r j : ℕ} (hj : j < malcevRank n r)
    (x y : Fin (malcevRank n r - j) → ℤ) :
    malcevTailMul n r j (x, y) ⟨0, Nat.sub_pos_of_lt hj⟩ =
      x ⟨0, Nat.sub_pos_of_lt hj⟩ + y ⟨0, Nat.sub_pos_of_lt hj⟩ := by
  have hprod : (⟨malcevTailCoord n r j (malcevTailMul n r j (x, y)),
        malcevTailCoord_mem n r j _⟩ : ↥(malcevFiltration n r j)) =
      ⟨malcevTailCoord n r j x, malcevTailCoord_mem n r j x⟩ *
        ⟨malcevTailCoord n r j y, malcevTailCoord_mem n r j y⟩ :=
    Subtype.ext (malcevTailCoord_malcevTailMul n r j x y)
  have hstep := congrArg (malcevStepCoord ⟨j, hj⟩) hprod
  rwa [malcevStepCoord_malcevTailCoord, malcevStepCoord_mul,
    malcevStepCoord_malcevTailCoord, malcevStepCoord_malcevTailCoord] at hstep

private lemma malcevTailPow_zero {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) (m : ℤ) :
    malcevTailPow hj h m ⟨0, Nat.sub_pos_of_lt hj⟩ = m * malcevStepCoord ⟨j, hj⟩ h := by
  have hpow : (⟨malcevTailCoord n r j (malcevTailPow hj h m),
        malcevTailCoord_mem n r j _⟩ : ↥(malcevFiltration n r j)) = h ^ m :=
    Subtype.ext (malcevTailCoord_malcevTailPow hj h m)
  have hstep := congrArg (malcevStepCoord ⟨j, hj⟩) hpow
  rwa [malcevStepCoord_malcevTailCoord, malcevStepCoord_zpow] at hstep

private lemma malcevTailCoord_mem_succ_iff {n r j : ℕ} (hj : j < malcevRank n r)
    (x : Fin (malcevRank n r - j) → ℤ) :
    malcevTailCoord n r j x ∈ malcevFiltration n r (j + 1) ↔
      x ⟨0, Nat.sub_pos_of_lt hj⟩ = 0 := by
  rw [← malcevStepCoord_eq_zero_iff ⟨j, hj⟩ ⟨malcevTailCoord n r j x, malcevTailCoord_mem n r j x⟩,
    malcevStepCoord_malcevTailCoord]

private noncomputable def malcevSubgroupStepIdeal {n r : ℕ}
    (K : Subgroup (FreeNilpotentGroup n r)) (j : Fin (malcevRank n r)) : Ideal ℤ where
  carrier := {z : ℤ | ∃ h : ↥(malcevFiltration n r j.val), h.1 ∈ K ∧ malcevStepCoord j h = z}
  zero_mem' := ⟨1, one_mem K, malcevStepCoord_one j⟩
  add_mem' := by
    rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, malcevStepCoord_mul j h₁ h₂⟩
  smul_mem' c := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h ^ c, zpow_mem hh c, malcevStepCoord_zpow j h c⟩

/-- Nonnegative integer exponent $d_j \ge 0$ generating the image of $\mathscr{N}^j \cap K$ in the
cyclic quotient $\mathscr{N}^j / \mathscr{N}^{j+1}$ relative to the basis element $\bar{b}_j$. -/
noncomputable def malcevSubgroupStepExp {n r : ℕ}
    (K : Subgroup (FreeNilpotentGroup n r)) (j : Fin (malcevRank n r)) : ℕ :=
  (Submodule.IsPrincipal.generator (malcevSubgroupStepIdeal K j)).natAbs

/-- An integer $z$ is the $j$-th filtration step exponent of an element of $\mathscr{N}^j \cap K$
modulo $\mathscr{N}^{j+1}$ if and only if $z$ is divisible by `malcevSubgroupStepExp K j`. -/
theorem exists_mem_malcevFiltration_inf_iff_dvd {n r : ℕ}
    (K : Subgroup (FreeNilpotentGroup n r)) (j : Fin (malcevRank n r)) (z : ℤ) :
    (∃ k ∈ malcevFiltration n r j.val ⊓ K,
      (malcevBasisElem n r j ^ z)⁻¹ * k ∈ malcevFiltration n r (j.val + 1)) ↔
      (malcevSubgroupStepExp K j : ℤ) ∣ z := by
  have mem_ideal : z ∈ malcevSubgroupStepIdeal K j ↔
      (malcevSubgroupStepExp K j : ℤ) ∣ z := by
    rw [malcevSubgroupStepExp, Int.natAbs_dvd,
      Submodule.IsPrincipal.mem_iff_eq_smul_generator]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, smul_eq_mul, mul_comm]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, smul_eq_mul, mul_comm]⟩⟩
  rw [← mem_ideal]
  refine ⟨fun ⟨k, ⟨hk_filt, hk_K⟩, hk_succ⟩ ↦
      ⟨⟨k, hk_filt⟩, hk_K, (malcevStepCoord_eq_iff j ⟨k, hk_filt⟩ z).mpr hk_succ⟩,
    fun ⟨h, hh_K, hstep⟩ ↦
      ⟨h.1, ⟨h.2, hh_K⟩, (malcevStepCoord_eq_iff j h z).mp hstep⟩⟩

/-- When `malcevSubgroupStepExp K j = 0`, the intersection $\mathscr{N}^j \cap K$ is contained in
$\mathscr{N}^{j+1}$. -/
theorem malcevFiltration_inf_le_succ_of_stepExp_eq_zero {n r : ℕ}
    {K : Subgroup (FreeNilpotentGroup n r)} {j : Fin (malcevRank n r)}
    (hd : malcevSubgroupStepExp K j = 0) :
    malcevFiltration n r j.val ⊓ K ≤ malcevFiltration n r (j.val + 1) := by
  intro k hk
  let z := malcevStepCoord j ⟨k, hk.1⟩
  have hdvd : (malcevSubgroupStepExp K j : ℤ) ∣ z :=
    (exists_mem_malcevFiltration_inf_iff_dvd K j z).mp
      ⟨k, hk, malcevStepCoord_spec j ⟨k, hk.1⟩⟩
  rw [hd, Nat.cast_zero, zero_dvd_iff] at hdvd
  exact (malcevStepCoord_eq_zero_iff j ⟨k, hk.1⟩).mp hdvd

/-- For every subgroup $K \le \mathscr{N}$ and index $j < q$, there exists $k \in \mathscr{N}^j
\cap K$ congruent to $b_j^{d_j}$ modulo $\mathscr{N}^{j+1}$, where $d_j$ is
`malcevSubgroupStepExp K j`. -/
theorem exists_mem_malcevFiltration_inf_stepExp {n r : ℕ}
    (K : Subgroup (FreeNilpotentGroup n r)) (j : Fin (malcevRank n r)) :
    ∃ k ∈ malcevFiltration n r j.val ⊓ K,
      (malcevBasisElem n r j ^ (malcevSubgroupStepExp K j : ℤ))⁻¹ * k ∈
        malcevFiltration n r (j.val + 1) :=
  (exists_mem_malcevFiltration_inf_iff_dvd K j _).mpr (dvd_refl _)

private lemma malcevTailCoord_eq_succ_of_head_zero {n r j : ℕ} (hj : j < malcevRank n r)
    (z : Fin (malcevRank n r - j) → ℤ) (hz0 : z ⟨0, Nat.sub_pos_of_lt hj⟩ = 0) :
    malcevTailCoord n r j z = malcevTailCoord n r (j + 1) (malcevIntTail z) := by
  rw [malcevTailCoord_eq_mul_succ hj z, hz0, zpow_zero, one_mul]
  rfl

private lemma malcevTail_intToRatVec {n r j : ℕ} (z : Fin (malcevRank n r - j) → ℤ) :
    malcevTail (intToRatVec z) = intToRatVec (malcevIntTail z) := by
  ext i
  rw [malcevTail_apply, intToRatVec_apply, intToRatVec_apply, malcevIntTail_apply]

/-- For every subgroup $K \le \mathscr{N}$ and filtration index $j$, there exists a cultural
endomorphism $f^j$ of $\mathbb{Q}^{q-j}_{s_j\dots s_{q-1}}$ pulling back
$d_j \mathbb{Z} \times \cdots \times d_{q-1} \mathbb{Z}$ to $(\beta^j)^{-1}(\mathscr{N}^j \cap K)$
as subsets of $\mathbb{Q}^{q-j}$. -/
theorem exists_malcevTailSubgroup_culturalMorphism {n r : ℕ}
    (K : Subgroup (FreeNilpotentGroup n r)) (j : ℕ) :
    ∃ f : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ),
      IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
        (ratWeightedCulture (malcevTailWeights n r j)) f ∧
      {x : Fin (malcevRank n r - j) → ℚ |
        ∃ z : Fin (malcevRank n r - j) → ℤ,
          x = intToRatVec z ∧ malcevTailCoord n r j z ∈ malcevFiltration n r j ⊓ K} =
      {x : Fin (malcevRank n r - j) → ℚ |
        ∀ i : Fin (malcevRank n r - j),
          ∃ m : ℤ, f x i = (malcevSubgroupStepExp K ⟨j + i.val, by omega⟩ : ℚ) * (m : ℚ)} := by
  suffices hrec : ∀ (d j : ℕ) (_ : malcevRank n r - j = d),
      ∃ f : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ),
        IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r j)) f ∧
        {x : Fin (malcevRank n r - j) → ℚ |
          ∃ z : Fin (malcevRank n r - j) → ℤ,
            x = intToRatVec z ∧ malcevTailCoord n r j z ∈ malcevFiltration n r j ⊓ K} =
        {x : Fin (malcevRank n r - j) → ℚ |
          ∀ i : Fin (malcevRank n r - j),
            ∃ m : ℤ, f x i = (malcevSubgroupStepExp K ⟨j + i.val, by omega⟩ : ℚ) * (m : ℚ)} from
    hrec (malcevRank n r - j) j rfl
  intro d
  induction d with
  | zero =>
    intro j hd
    refine ⟨id, isCulturalMorphism_id _, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, id_eq]
    refine ⟨fun _ i ↦ Fin.elim0 (Fin.cast hd i), fun _ ↦ ⟨fun _ ↦ 0, ?_, ?_⟩⟩
    · ext i; exact Fin.elim0 (Fin.cast hd i)
    · have hmem := malcevTailCoord_mem n r j (fun _ ↦ 0)
      have hbot : malcevFiltration n r j = ⊥ := malcevFiltration_ge n r (by omega)
      have h1 : malcevTailCoord n r j (fun _ ↦ 0) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
      exact ⟨hmem, h1 ▸ one_mem K⟩
  | succ d ih =>
    intro j hd
    have hj : j < malcevRank n r := by omega
    obtain ⟨f₁, hf₁, hset₁⟩ := ih (j + 1) (by omega)
    have hiff₁ : ∀ y' : Fin (malcevRank n r - (j + 1)) → ℚ,
        (∃ w : Fin (malcevRank n r - (j + 1)) → ℤ,
          y' = intToRatVec w ∧ malcevTailCoord n r (j + 1) w ∈ malcevFiltration n r (j + 1) ⊓ K) ↔
        ∀ i : Fin (malcevRank n r - (j + 1)),
          ∃ m : ℤ, f₁ y' i =
            (malcevSubgroupStepExp K ⟨(j + 1) + i.val, by omega⟩ : ℚ) * (m : ℚ) :=
      fun y' ↦ by simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hset₁ y'
    let j₀ : Fin (malcevRank n r) := ⟨j, hj⟩
    let dj : ℕ := malcevSubgroupStepExp K j₀
    let consRat : ℚ × (Fin (malcevRank n r - (j + 1)) → ℚ) → (Fin (malcevRank n r - j) → ℚ) :=
      fun p i ↦ if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
    rcases eq_or_ne dj 0 with hdj0 | hdj_ne
    · -- Case d_j = 0
      let f : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ) :=
        fun x ↦ consRat (malcevHead hj x, f₁ (malcevTail x))
      have hf_mor : IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r j)) f :=
        (isCulturalMorphism_malcevCons_rat hj).comp
          ((isCulturalMorphism_malcevHead hj).prodMk (hf₁.comp isCulturalMorphism_malcevTail))
      refine ⟨f, hf_mor, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, rfl, hz_mem⟩
        have hz_succ : malcevTailCoord n r j z ∈ malcevFiltration n r (j + 1) :=
          malcevFiltration_inf_le_succ_of_stepExp_eq_zero hdj0 hz_mem
        have hz0 : z ⟨0, Nat.sub_pos_of_lt hj⟩ = 0 :=
          (malcevTailCoord_mem_succ_iff hj z).mp hz_succ
        have htail_mem : malcevTailCoord n r (j + 1) (malcevIntTail z) ∈
            malcevFiltration n r (j + 1) ⊓ K := by
          rw [← malcevTailCoord_eq_succ_of_head_zero hj z hz0]
          exact ⟨hz_succ, hz_mem.2⟩
        have htail_f := (hiff₁ (malcevTail (intToRatVec z))).mp
          ⟨malcevIntTail z, malcevTail_intToRatVec z, htail_mem⟩
        intro i
        rcases eq_or_ne i.val 0 with hi0 | hi_ne
        · refine ⟨0, ?_⟩
          have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
          subst hieq
          simp [f, consRat, malcevHead_apply, hz0]
        · obtain ⟨m, hm⟩ := htail_f ⟨i.val - 1, by omega⟩
          refine ⟨m, ?_⟩
          have hidx : (⟨(j + 1) + (i.val - 1), by omega⟩ : Fin (malcevRank n r)) =
              ⟨j + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [f, consRat, hi_ne, ↓reduceDIte]
          rwa [hidx] at hm
      · intro hfx
        obtain ⟨m₀, hm₀⟩ := hfx ⟨0, Nat.sub_pos_of_lt hj⟩
        have hj0_eq : (⟨j + 0, by omega⟩ : Fin (malcevRank n r)) = j₀ := Fin.ext (by simp [j₀])
        have hx0 : x ⟨0, Nat.sub_pos_of_lt hj⟩ = 0 := by
          simp only [f, consRat, ↓reduceDIte, malcevHead_apply, hj0_eq] at hm₀
          change x ⟨0, Nat.sub_pos_of_lt hj⟩ = (dj : ℚ) * (m₀ : ℚ) at hm₀
          rw [hdj0, Nat.cast_zero, zero_mul] at hm₀
          exact hm₀
        have htail_f : ∀ k : Fin (malcevRank n r - (j + 1)),
            ∃ m : ℤ, f₁ (malcevTail x) k =
              (malcevSubgroupStepExp K ⟨(j + 1) + k.val, by omega⟩ : ℚ) * (m : ℚ) := by
          intro k
          obtain ⟨m, hm⟩ := hfx ⟨k.val + 1, by omega⟩
          refine ⟨m, ?_⟩
          have hne : (⟨k.val + 1, by omega⟩ : Fin (malcevRank n r - j)).val ≠ 0 := by dsimp; omega
          simp only [f, consRat, hne, ↓reduceDIte] at hm
          have hk_eq : (⟨(⟨k.val + 1, by omega⟩ : Fin (malcevRank n r - j)).val - 1,
              by omega⟩ : Fin (malcevRank n r - (j + 1))) = k := Fin.ext (by dsimp)
          have hidx : (⟨j + (k.val + 1), by omega⟩ : Fin (malcevRank n r)) =
              ⟨(j + 1) + k.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hk_eq, hidx] at hm
        obtain ⟨w, hw_eq, hw_mem⟩ := (hiff₁ (malcevTail x)).mpr htail_f
        let z : Fin (malcevRank n r - j) → ℤ :=
          fun i ↦ if hi : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩
        refine ⟨z, ?_, ?_⟩
        · ext i
          rcases eq_or_ne i.val 0 with hi0 | hi_ne
          · have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
            subst hieq
            simp [z, hx0]
          · have hti := congrFun hw_eq ⟨i.val - 1, by omega⟩
            rw [malcevTail_apply, intToRatVec_apply] at hti
            have hieq : (⟨(⟨i.val - 1, by omega⟩ : Fin (malcevRank n r - (j + 1))).val + 1,
                by omega⟩ : Fin (malcevRank n r - j)) = i := Fin.ext (by dsimp; omega)
            rw [hieq] at hti
            simp [z, hi_ne, hti]
        · have hz0 : z ⟨0, Nat.sub_pos_of_lt hj⟩ = 0 := by simp [z]
          have hztail : malcevIntTail z = w := by
            ext k; rw [malcevIntTail_apply]; simp [z]
          rw [malcevTailCoord_eq_succ_of_head_zero hj z hz0, hztail]
          exact ⟨malcevFiltration_antitone n r (Nat.le_succ j) hw_mem.1, hw_mem.2⟩
    · -- Case d_j ≠ 0
      have hdj_rat : (dj : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdj_ne
      obtain ⟨k_val, ⟨hk_filt, hk_K⟩, hk_succ⟩ := exists_mem_malcevFiltration_inf_stepExp K j₀
      let k : ↥(malcevFiltration n r j) := ⟨k_val, hk_filt⟩
      have hk_step : malcevStepCoord j₀ k = (dj : ℤ) :=
        (malcevStepCoord_eq_iff j₀ k (dj : ℤ)).mpr hk_succ
      let s := malcevWeight n r j₀
      have hdiv_neg : IsCulturalMorphism (ratSingleCulture s) (ratSingleCulture s)
          (fun q : ℚ ↦ -q / (dj : ℚ)) := by
        have heq : (fun q : ℚ ↦ -q / (dj : ℚ)) = fun q ↦ (-(dj : ℚ)⁻¹) * q + 0 := by
          ext q; ring
        rw [heq]; exact isCulturalMorphism_affine_ratSingleCulture s (-(dj : ℚ)⁻¹) 0
      have hdiv_pos : IsCulturalMorphism (ratSingleCulture s) (ratSingleCulture s)
          (fun q : ℚ ↦ q / (dj : ℚ)) := by
        have heq : (fun q : ℚ ↦ q / (dj : ℚ)) = fun q ↦ (dj : ℚ)⁻¹ * q + 0 := by
          ext q; ring
        rw [heq]; exact isCulturalMorphism_affine_ratSingleCulture s (dj : ℚ)⁻¹ 0
      let lNeg : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ) :=
        fun x ↦ malcevTailPowRat hj k (-malcevHead hj x / (dj : ℚ))
      let lPos : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ) :=
        fun x ↦ malcevTailPowRat hj k (malcevHead hj x / (dj : ℚ))
      have hlNeg : IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r j)) lNeg :=
        (isCulturalMorphism_malcevTailPowRat hj k).comp
          (hdiv_neg.comp (isCulturalMorphism_malcevHead hj))
      have hlPos : IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r j)) lPos :=
        (isCulturalMorphism_malcevTailPowRat hj k).comp
          (hdiv_pos.comp (isCulturalMorphism_malcevHead hj))
      let yMap : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ) :=
        fun x ↦ malcevTailMulRat n r j (lNeg x, x)
      have hyMap : IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r j)) yMap :=
        (isCulturalMorphism_malcevTailMulRat n r j).comp (hlNeg.prodMk (isCulturalMorphism_id _))
      let f' : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - (j + 1)) → ℚ) :=
        fun x ↦ f₁ (malcevTail (yMap x))
      have hf' : IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r (j + 1))) f' :=
        hf₁.comp (isCulturalMorphism_malcevTail.comp hyMap)
      let f : (Fin (malcevRank n r - j) → ℚ) → (Fin (malcevRank n r - j) → ℚ) :=
        fun x ↦ consRat (malcevHead hj x, f' x)
      have hf_mor : IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
          (ratWeightedCulture (malcevTailWeights n r j)) f :=
        (isCulturalMorphism_malcevCons_rat hj).comp ((isCulturalMorphism_malcevHead hj).prodMk hf')
      -- Lattice computation on d_j ℤ × ℤ^{q - j - 1}
      have hlattice : ∀ (z : Fin (malcevRank n r - j) → ℤ) (m : ℤ),
          z ⟨0, Nat.sub_pos_of_lt hj⟩ = (dj : ℤ) * m →
          let yz := malcevTailMul n r j (malcevTailPow hj k (-m), z)
          yMap (intToRatVec z) = intToRatVec yz ∧
            yz ⟨0, Nat.sub_pos_of_lt hj⟩ = 0 ∧
            k.1 ^ (-m) * malcevTailCoord n r j z =
              malcevTailCoord n r (j + 1) (malcevIntTail yz) ∧
            malcevTailMulRat n r j (lPos (intToRatVec z), yMap (intToRatVec z)) =
              intToRatVec z := by
        intro z m hzm yz
        have hhead_z : malcevHead hj (intToRatVec z) = (dj : ℚ) * (m : ℚ) := by
          rw [malcevHead_apply, intToRatVec_apply, hzm]; push_cast; rfl
        have hquot_neg : -malcevHead hj (intToRatVec z) / (dj : ℚ) = ((-m : ℤ) : ℚ) := by
          rw [hhead_z, Int.cast_neg]; field_simp [hdj_rat]
        have hquot_pos : malcevHead hj (intToRatVec z) / (dj : ℚ) = (m : ℚ) := by
          rw [hhead_z]; field_simp [hdj_rat]
        have hy_eq : yMap (intToRatVec z) = intToRatVec yz := by
          dsimp only [yMap, lNeg]
          rw [hquot_neg, malcevTailPowRat_int, malcevTailMulRat_int]
        have hyz0 : yz ⟨0, Nat.sub_pos_of_lt hj⟩ = 0 := by
          dsimp only [yz]
          rw [malcevTailMul_zero hj, malcevTailPow_zero hj, hk_step, hzm]
          ring
        have hcoord_yz : k.1 ^ (-m) * malcevTailCoord n r j z =
            malcevTailCoord n r (j + 1) (malcevIntTail yz) := by
          rw [← malcevTailCoord_malcevTailPow hj k (-m),
            ← malcevTailCoord_malcevTailMul n r j,
            malcevTailCoord_eq_succ_of_head_zero hj yz hyz0]
        have hrec_int : malcevTailMul n r j (malcevTailPow hj k m, yz) = z := by
          apply (malcevTailCoord_bijective n r j).1
          apply Subtype.ext
          change malcevTailCoord n r j (malcevTailMul n r j (malcevTailPow hj k m, yz)) =
            malcevTailCoord n r j z
          rw [malcevTailCoord_malcevTailMul, malcevTailCoord_malcevTailPow,
            malcevTailCoord_malcevTailMul, malcevTailCoord_malcevTailPow,
            ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        have hmul_pos : malcevTailMulRat n r j (lPos (intToRatVec z), yMap (intToRatVec z)) =
            intToRatVec z := by
          dsimp only [lPos]
          rw [hquot_pos, malcevTailPowRat_int, hy_eq, malcevTailMulRat_int, hrec_int]
        exact ⟨hy_eq, hyz0, hcoord_yz, hmul_pos⟩
      -- Extend the head-vanishing and reconstruction identities to all x ∈ ℚ^{q - j}
      let S : Fin (malcevRank n r - j) → Set ℚ := fun i ↦
        if i.val = 0 then {q : ℚ | ∃ m : ℤ, q = (dj : ℚ) * (m : ℚ)}
        else Set.range (Int.cast : ℤ → ℚ)
      have hS_inf : ∀ i : Fin (malcevRank n r - j), (S i).Infinite := fun i ↦ by
        dsimp only [S]
        split_ifs
        · exact infinite_ratScaledIntSet hdj_rat
        · exact Set.infinite_range_of_injective Int.cast_injective
      have hS_mem : ∀ x : Fin (malcevRank n r - j) → ℚ, (∀ i, x i ∈ S i) →
          ∃ (z : Fin (malcevRank n r - j) → ℤ) (m : ℤ),
            x = intToRatVec z ∧ z ⟨0, Nat.sub_pos_of_lt hj⟩ = (dj : ℤ) * m := by
        intro x hx
        have hx0 := hx ⟨0, Nat.sub_pos_of_lt hj⟩
        dsimp only [S] at hx0
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hx0
        obtain ⟨m, hm⟩ := hx0
        have hxi : ∀ (i : Fin (malcevRank n r - j)), i.val ≠ 0 → ∃ zi : ℤ, (zi : ℚ) = x i := by
          intro i hi_ne
          have hmem := hx i
          dsimp only [S] at hmem
          rwa [ite_eq_right_iff.mpr fun h ↦ (hi_ne h).elim] at hmem
        let z : Fin (malcevRank n r - j) → ℤ := fun i ↦
          if hi : i.val = 0 then (dj : ℤ) * m else Classical.choose (hxi i hi)
        refine ⟨z, m, ?_, by simp [z]⟩
        ext i
        rcases eq_or_ne i.val 0 with hi0 | hi_ne
        · have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
          subst hieq
          rw [intToRatVec_apply]; simp only [z, ↓reduceDIte]; push_cast; exact hm
        · rw [intToRatVec_apply]; simp only [z, hi_ne, ↓reduceDIte]
          exact (Classical.choose_spec (hxi i hi_ne)).symm
      have hpy : ∀ x : Fin (malcevRank n r - j) → ℚ, malcevHead hj (yMap x) = 0 := by
        have hfun_eq : (fun x (_ : Fin 1) ↦ malcevHead hj (yMap x)) = fun _ _ ↦ 0 := by
          refine culturalMorphism_eq_of_eq_on_infinite_grid
            ((isCulturalMorphism_finOneConst_rat s).comp
              ((isCulturalMorphism_malcevHead hj).comp hyMap))
            (isCulturalMorphism_const _ _ _) S hS_inf fun x hx ↦ ?_
          obtain ⟨z, m, rfl, hzm⟩ := hS_mem x hx
          obtain ⟨hy_eq, hyz0, _, _⟩ := hlattice z m hzm
          ext _
          rw [hy_eq, malcevHead_apply, intToRatVec_apply, hyz0, Int.cast_zero]
        exact fun x ↦ congrFun (congrFun hfun_eq x) 0
      have hx_rec : ∀ x : Fin (malcevRank n r - j) → ℚ,
          malcevTailMulRat n r j (lPos x, yMap x) = x := by
        have hfun_eq : (fun x ↦ malcevTailMulRat n r j (lPos x, yMap x)) = id := by
          refine culturalMorphism_eq_of_eq_on_infinite_grid
            ((isCulturalMorphism_malcevTailMulRat n r j).comp (hlPos.prodMk hyMap))
            (isCulturalMorphism_id _) S hS_inf fun x hx ↦ ?_
          obtain ⟨z, m, rfl, hzm⟩ := hS_mem x hx
          exact (hlattice z m hzm).2.2.2
        exact fun x ↦ congrFun hfun_eq x
      refine ⟨f, hf_mor, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, rfl, hz_filt, hz_K⟩
        have hdvd : (dj : ℤ) ∣ z ⟨0, Nat.sub_pos_of_lt hj⟩ := by
          refine (exists_mem_malcevFiltration_inf_iff_dvd K j₀ _).mp
            ⟨malcevTailCoord n r j z, ⟨hz_filt, hz_K⟩, ?_⟩
          change (malcevBasisElem n r ⟨j, hj⟩ ^ z ⟨0, Nat.sub_pos_of_lt hj⟩)⁻¹ *
              malcevTailCoord n r j z ∈ malcevFiltration n r (j + 1)
          rw [malcevTailCoord_eq_mul_succ hj z, inv_mul_cancel_left]
          exact malcevTailCoord_mem n r (j + 1) _
        obtain ⟨m, hzm⟩ := hdvd
        obtain ⟨hy_eq, _, hcoord_yz, _⟩ := hlattice z m hzm
        let yz := malcevTailMul n r j (malcevTailPow hj k (-m), z)
        have htail_mem : malcevTailCoord n r (j + 1) (malcevIntTail yz) ∈
            malcevFiltration n r (j + 1) ⊓ K := by
          refine ⟨malcevTailCoord_mem n r (j + 1) _, ?_⟩
          rw [← hcoord_yz]
          exact K.mul_mem (K.zpow_mem hk_K (-m)) hz_K
        have htail_y : malcevTail (yMap (intToRatVec z)) = intToRatVec (malcevIntTail yz) := by
          rw [hy_eq, malcevTail_intToRatVec]
        have htail_f := (hiff₁ (malcevTail (yMap (intToRatVec z)))).mp
          ⟨malcevIntTail yz, htail_y, htail_mem⟩
        intro i
        rcases eq_or_ne i.val 0 with hi0 | hi_ne
        · refine ⟨m, ?_⟩
          have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
          subst hieq
          have hj0_eq : (⟨j + 0, by omega⟩ : Fin (malcevRank n r)) = j₀ := Fin.ext (by simp [j₀])
          simp only [f, consRat, ↓reduceDIte, malcevHead_apply, intToRatVec_apply, hj0_eq]
          rw [hzm]; push_cast; rfl
        · obtain ⟨m', hm'⟩ := htail_f ⟨i.val - 1, by omega⟩
          refine ⟨m', ?_⟩
          have hidx : (⟨(j + 1) + (i.val - 1), by omega⟩ : Fin (malcevRank n r)) =
              ⟨j + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [f, consRat, hi_ne, ↓reduceDIte, f']
          rwa [hidx] at hm'
      · intro hfx
        obtain ⟨m, hm₀⟩ := hfx ⟨0, Nat.sub_pos_of_lt hj⟩
        have hj0_eq : (⟨j + 0, by omega⟩ : Fin (malcevRank n r)) = j₀ := Fin.ext (by simp [j₀])
        have hx0 : malcevHead hj x = (dj : ℚ) * (m : ℚ) := by
          simpa only [f, consRat, ↓reduceDIte, hj0_eq] using hm₀
        have htail_f : ∀ i' : Fin (malcevRank n r - (j + 1)),
            ∃ m' : ℤ, f₁ (malcevTail (yMap x)) i' =
              (malcevSubgroupStepExp K ⟨(j + 1) + i'.val, by omega⟩ : ℚ) * (m' : ℚ) := by
          intro i'
          obtain ⟨m', hm'⟩ := hfx ⟨i'.val + 1, by omega⟩
          refine ⟨m', ?_⟩
          have hne : (⟨i'.val + 1, by omega⟩ : Fin (malcevRank n r - j)).val ≠ 0 := by dsimp; omega
          simp only [f, consRat, hne, ↓reduceDIte, f'] at hm'
          have hi'_eq : (⟨(⟨i'.val + 1, by omega⟩ : Fin (malcevRank n r - j)).val - 1,
              by omega⟩ : Fin (malcevRank n r - (j + 1))) = i' := Fin.ext (by dsimp)
          have hidx : (⟨j + (i'.val + 1), by omega⟩ : Fin (malcevRank n r)) =
              ⟨(j + 1) + i'.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hi'_eq, hidx] at hm'
        obtain ⟨w, hw_eq, hw_mem⟩ := (hiff₁ (malcevTail (yMap x))).mpr htail_f
        let w₀ : Fin (malcevRank n r - j) → ℤ :=
          fun i ↦ if hi : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩
        have hy_int : yMap x = intToRatVec w₀ := by
          ext i
          rcases eq_or_ne i.val 0 with hi0 | hi_ne
          · have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
            subst hieq
            have hp0 := hpy x
            rw [malcevHead_apply] at hp0
            simp [w₀, hp0]
          · have hwi := congrFun hw_eq ⟨i.val - 1, by omega⟩
            rw [malcevTail_apply, intToRatVec_apply] at hwi
            have hieq : (⟨(⟨i.val - 1, by omega⟩ : Fin (malcevRank n r - (j + 1))).val + 1,
                by omega⟩ : Fin (malcevRank n r - j)) = i := Fin.ext (by dsimp; omega)
            rw [hieq] at hwi
            simp [w₀, hi_ne, hwi]
        have hlPos_int : lPos x = intToRatVec (malcevTailPow hj k m) := by
          dsimp only [lPos]
          have hquot : malcevHead hj x / (dj : ℚ) = (m : ℚ) := by
            rw [hx0]; field_simp [hdj_rat]
          rw [hquot, malcevTailPowRat_int]
        let z : Fin (malcevRank n r - j) → ℤ := malcevTailMul n r j (malcevTailPow hj k m, w₀)
        have hxz : x = intToRatVec z := by
          rw [← hx_rec x, hlPos_int, hy_int, malcevTailMulRat_int]
        have hzm : z ⟨0, Nat.sub_pos_of_lt hj⟩ = (dj : ℤ) * m := by
          apply Int.cast_injective (α := ℚ)
          rw [← intToRatVec_apply, ← hxz, ← malcevHead_apply hj x, hx0]
          push_cast; rfl
        obtain ⟨hy_eq, _, hcoord_yz, _⟩ := hlattice z m hzm
        let yz := malcevTailMul n r j (malcevTailPow hj k (-m), z)
        have hw_yz : malcevIntTail yz = w := by
          apply intToRatVec_injective
          rw [← malcevTail_intToRatVec, ← hy_eq, ← hxz, hw_eq]
        refine ⟨z, hxz, malcevTailCoord_mem n r j z, ?_⟩
        have hprod_K : k.1 ^ (-m) * malcevTailCoord n r j z ∈ K := by
          rw [hcoord_yz, hw_yz]
          exact hw_mem.2
        have hcancel : malcevTailCoord n r j z =
            k.1 ^ m * (k.1 ^ (-m) * malcevTailCoord n r j z) := by
          rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        rw [hcancel]
        exact K.mul_mem (K.zpow_mem hk_K m) hprod_K

/-- Every subgroup $K \le \mathscr{N}$ of the free nilpotent group is cut out in Mal'cev
coordinates, inside $\mathbb{Q}^q$, as the preimage of
$d_0 \mathbb{Z} \times \cdots \times d_{q-1} \mathbb{Z}$ under a cultural endomorphism of
$\mathbb{Q}^q_{s_0\dots s_{q-1}}$. -/
theorem exists_malcevSubgroup_culturalMorphism {n r : ℕ}
    (K : Subgroup (FreeNilpotentGroup n r)) :
    ∃ f : (Fin (malcevRank n r) → ℚ) → (Fin (malcevRank n r) → ℚ),
      IsCulturalMorphism (ratWeightedCulture (malcevWeight n r))
        (ratWeightedCulture (malcevWeight n r)) f ∧
      {x : Fin (malcevRank n r) → ℚ |
        ∃ z : Fin (malcevRank n r) → ℤ, x = intToRatVec z ∧ malcevCoord n r z ∈ K} =
      {x : Fin (malcevRank n r) → ℚ |
        ∀ j : Fin (malcevRank n r),
          ∃ m : ℤ, f x j = (malcevSubgroupStepExp K j : ℚ) * (m : ℚ)} := by
  obtain ⟨f, hf_mor, hf_set⟩ := exists_malcevTailSubgroup_culturalMorphism K 0
  have hw0 : malcevTailWeights n r 0 = malcevWeight n r := by
    ext j
    rw [malcevTailWeights_apply]
    congr 1
    exact Fin.ext (Nat.zero_add j.val)
  rw [hw0] at hf_mor
  refine ⟨f, hf_mor, ?_⟩
  ext x
  have hx_iff := Set.ext_iff.mp hf_set x
  simp only [Set.mem_ofPred_eq, malcevFiltration_zero, top_inf_eq] at hx_iff ⊢
  refine (exists_congr fun z ↦ and_congr_right fun _ ↦ ?_).trans
    (hx_iff.trans (forall_congr' fun j ↦ ?_))
  · rw [malcevCoord_eq_tailCoord_zero]
  · have hj0 : (⟨0 + j.val, by omega⟩ : Fin (malcevRank n r)) = j :=
      Fin.ext (Nat.zero_add j.val)
    rw [hj0]

/-- Integer-coordinate membership criterion induced by a subset equality characterizing
$\beta^{-1}(K) \subseteq \mathbb{Q}^q$. -/
theorem malcevCoord_mem_iff_culturalMorphism {n r : ℕ}
    {K : Subgroup (FreeNilpotentGroup n r)}
    {f : (Fin (malcevRank n r) → ℚ) → (Fin (malcevRank n r) → ℚ)}
    (hf : {x : Fin (malcevRank n r) → ℚ |
        ∃ z : Fin (malcevRank n r) → ℤ, x = intToRatVec z ∧ malcevCoord n r z ∈ K} =
      {x : Fin (malcevRank n r) → ℚ |
        ∀ j : Fin (malcevRank n r),
          ∃ m : ℤ, f x j = (malcevSubgroupStepExp K j : ℚ) * (m : ℚ)})
    (z : Fin (malcevRank n r) → ℤ) :
    malcevCoord n r z ∈ K ↔
      ∀ j : Fin (malcevRank n r),
        ∃ m : ℤ, f (intToRatVec z) j = (malcevSubgroupStepExp K j : ℚ) * (m : ℚ) := by
  have hz_iff := Set.ext_iff.mp hf (intToRatVec z)
  simp only [Set.mem_ofPred_eq] at hz_iff
  refine ⟨fun hz ↦ hz_iff.mp ⟨z, rfl, hz⟩, fun hfz ↦ ?_⟩
  obtain ⟨z', hz_eq, hz'_mem⟩ := hz_iff.mpr hfz
  rwa [intToRatVec_injective hz_eq]

end Lemma81

/-! ### 2. Defining $\gamma^{r+1} G$ by Equations and Congruences (§9, Theorem 9.1) -/

section Theorem91

private lemma lowerCentralSeries_quotient_eq_bot (G : Type*) [Group G] (r : ℕ) :
    (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries r)).lowerCentralSeries r = ⊥ := by
  let N := (⊤ : Subgroup G).lowerCentralSeries r
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hmap : ∀ k : ℕ,
      ((⊤ : Subgroup G).lowerCentralSeries k).map π =
        (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => simp [Subgroup.map_top_of_surjective π hsurj]
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator, ih,
        Subgroup.map_top_of_surjective π hsurj, Subgroup.lowerCentralSeries_succ]
  rw [← hmap r, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

private lemma malcevTailCoord_zero_vec (n r k : ℕ) :
    malcevTailCoord n r k 0 = 1 := by
  suffices hrec : ∀ d k : ℕ, malcevRank n r - k = d → malcevTailCoord n r k 0 = 1 from
    hrec (malcevRank n r - k) k rfl
  intro d
  induction d with
  | zero =>
    intro k hd
    have hmem := malcevTailCoord_mem n r k 0
    rw [malcevFiltration_ge n r (by omega), Subgroup.mem_bot] at hmem
    exact hmem
  | succ d ih =>
    intro k hd
    have hk : k < malcevRank n r := by omega
    rw [malcevTailCoord_eq_mul_succ hk 0, Pi.zero_apply, zpow_zero, one_mul]
    exact ih (k + 1) (by omega)

private lemma malcevCoord_padInt_eq_prod {n r : ℕ} (hr1 : 1 ≤ r) (x : Fin n → ℤ) :
    malcevCoord n r (fun j ↦ if hj : j.val < n then x ⟨j.val, hj⟩ else 0) =
      (List.ofFn fun i : Fin n ↦ freeNilpotentGen n r i ^ x i).prod := by
  have hn_le : n ≤ malcevRank n r := malcevRank_ge_of_pos hr1
  let padInt : Fin (malcevRank n r) → ℤ :=
    fun j ↦ if hj : j.val < n then x ⟨j.val, hj⟩ else 0
  let L : List (FreeNilpotentGroup n r) :=
    List.ofFn fun i : Fin n ↦ freeNilpotentGen n r i ^ x i
  have hstep : ∀ m k : ℕ, m ≤ n → n - m = k →
      malcevTailCoord n r k (fun i ↦ padInt ⟨k + i.val, by omega⟩) =
        (L.drop k).prod := by
    intro m
    induction m with
    | zero =>
      rintro k _ rfl
      have hzero : (fun i : Fin (malcevRank n r - (n - 0)) ↦
          padInt ⟨(n - 0) + i.val, by omega⟩) = 0 := by
        ext i
        dsimp only [padInt]
        exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      have hdrop : L.drop (n - 0) = [] := by
        rw [Nat.sub_zero, List.drop_eq_nil_iff, List.length_ofFn]
      rw [hzero, malcevTailCoord_zero_vec, hdrop, List.prod_nil]
    | succ m ih =>
      rintro k hm rfl
      have hk_lt_n : n - (m + 1) < n := by omega
      have hk_lt_q : n - (m + 1) < malcevRank n r := lt_of_lt_of_le hk_lt_n hn_le
      rw [malcevTailCoord_eq_mul_succ hk_lt_q]
      have hhead : malcevBasisElem n r ⟨n - (m + 1), hk_lt_q⟩ ^
            padInt ⟨(n - (m + 1)) + 0, by omega⟩ =
          freeNilpotentGen n r ⟨n - (m + 1), hk_lt_n⟩ ^ x ⟨n - (m + 1), hk_lt_n⟩ := by
        have hgen := malcevBasisElem_gen hr1 ⟨n - (m + 1), hk_lt_n⟩
        have hpad : padInt ⟨(n - (m + 1)) + 0, by omega⟩ = x ⟨n - (m + 1), hk_lt_n⟩ := by
          dsimp only [padInt]
          simp [hk_lt_n]
        rw [hpad, ← hgen]
      have htail_fn : (fun i : Fin (malcevRank n r - ((n - (m + 1)) + 1)) ↦
            padInt ⟨(n - (m + 1)) + (i.val + 1), by omega⟩) =
          fun i : Fin (malcevRank n r - ((n - (m + 1)) + 1)) ↦
            padInt ⟨((n - (m + 1)) + 1) + i.val, by omega⟩ := by
        ext i; congr 2; omega
      have htail_ih : malcevTailCoord n r ((n - (m + 1)) + 1)
            (fun i ↦ padInt ⟨((n - (m + 1)) + 1) + i.val, by omega⟩) =
          (L.drop ((n - (m + 1)) + 1)).prod :=
        ih ((n - (m + 1)) + 1) (by omega) (by omega)
      have hlen_L : n - (m + 1) < L.length := by rw [List.length_ofFn]; exact hk_lt_n
      have hdrop_cons : (L.drop (n - (m + 1))).prod =
          freeNilpotentGen n r ⟨n - (m + 1), hk_lt_n⟩ ^ x ⟨n - (m + 1), hk_lt_n⟩ *
            (L.drop ((n - (m + 1)) + 1)).prod := by
        rw [List.drop_eq_getElem_cons hlen_L, List.prod_cons, List.getElem_ofFn]
      rw [hhead, htail_fn, htail_ih, hdrop_cons]
  have hfull := hstep n 0 le_rfl (Nat.sub_self n)
  rw [List.drop_zero] at hfull
  have hpad0 : (fun i : Fin (malcevRank n r - 0) ↦ padInt ⟨0 + i.val, by omega⟩) = padInt := by
    ext i; congr 1; exact Fin.ext (Nat.zero_add i.val)
  rw [hpad0] at hfull
  exact (malcevCoord_eq_tailCoord_zero n r padInt).trans hfull

/-- For any group $G$, elements $g_0, \dots, g_{n-1} \in G$, and integer $r \ge 0$, membership of
the ordered power product $g_0^{x_0} \cdots g_{n-1}^{x_{n-1}}$ ($x \in \mathbb{Z}^n$) in the
$(r+1)$-st lower central subgroup $\gamma^{r+1} G$ is equivalent to a finite system of rational
polynomial congruences $P_j(x) \in d_j \mathbb{Z}$ of total degree at most $r$. -/
theorem exists_lowerCentralSeries_poly_congruences {G : Type*} [Group G] {n : ℕ}
    (g : Fin n → G) (r : ℕ) :
    ∃ (q : ℕ) (P : Fin q → MvPolynomial (Fin n) ℚ) (d : Fin q → ℕ),
      (∀ j : Fin q, (P j).totalDegree ≤ r) ∧
      ∀ x : Fin n → ℤ,
        (List.ofFn fun i : Fin n ↦ g i ^ x i).prod ∈ (⊤ : Subgroup G).lowerCentralSeries r ↔
          ∀ j : Fin q, ∃ m : ℤ, MvPolynomial.eval (intToRatVec x) (P j) = (d j : ℚ) * (m : ℚ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun x ↦ ?_⟩
    rw [Subgroup.lowerCentralSeries_zero]
    exact ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ Subgroup.mem_top _⟩
  · let q := malcevRank n r
    let N := (⊤ : Subgroup G).lowerCentralSeries r
    let π : G →* G ⧸ N := QuotientGroup.mk' N
    have hvan : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries r = ⊥ :=
      lowerCentralSeries_quotient_eq_bot G r
    let t : FreeNilpotentGroup n r →* G ⧸ N :=
      freeNilpotentLift n r (fun i ↦ π (g i)) hvan
    let K : Subgroup (FreeNilpotentGroup n r) := t.ker
    obtain ⟨f, hf_mor, hf_set⟩ := exists_malcevSubgroup_culturalMorphism K
    let padRat : (Fin n → ℚ) → (Fin q → ℚ) :=
      fun y j ↦ if hj : j.val < n then y ⟨j.val, hj⟩ else 0
    have hpad_mor : IsCulturalMorphism (ratWeightedCulture (fun _ : Fin n ↦ 1))
        (ratWeightedCulture (malcevWeight n r)) padRat := by
      rw [isCulturalMorphism_into_ratWeightedCulture_iff]
      intro j
      by_cases hj : j.val < n
      · let i : Fin n := ⟨j.val, hj⟩
        have hw : malcevWeight n r j = 1 := by
          have hji : j = ⟨i.val, lt_of_lt_of_le i.isLt (malcevRank_ge_of_pos hr1)⟩ :=
            Fin.ext rfl
          rw [hji]
          exact malcevWeight_of_lt hr1 i
        have hfn : (fun y : Fin n → ℚ ↦ padRat y j) = fun y ↦ y i := by
          ext y; simp [padRat, hj, i]
        rw [hw, hfn]
        exact ratCoord_mem (fun _ : Fin n ↦ 1) i
      · have hfn : (fun y : Fin n → ℚ ↦ padRat y j) = Function.const (Fin n → ℚ) 0 := by
          ext y; simp [padRat, hj]
        rw [hfn]
        exact (ratWeightedCulture (fun _ : Fin n ↦ 1)).const_mem 0 (malcevWeight n r j)
    have hf_pad : IsCulturalMorphism (ratWeightedCulture (fun _ : Fin n ↦ 1))
        (ratWeightedCulture (malcevWeight n r)) (f ∘ padRat) :=
      hf_mor.comp hpad_mor
    choose P hP_mem hP_eval using
      (isCulturalMorphism_ratWeightedCulture_iff _ _ (f ∘ padRat)).mp hf_pad
    refine ⟨q, P, fun j ↦ malcevSubgroupStepExp K j, fun j ↦ ?_, fun x ↦ ?_⟩
    · exact (mem_weightedPolySubmodule_const_one_iff_totalDegree.mp (hP_mem j)).trans
        (malcevWeight_mem_Icc j).2
    · let padInt : Fin q → ℤ := fun j ↦ if hj : j.val < n then x ⟨j.val, hj⟩ else 0
      have hpad_cast : intToRatVec padInt = padRat (intToRatVec x) := by
        ext j
        rw [intToRatVec_apply]
        dsimp only [padInt, padRat]
        split_ifs with hj
        · rw [intToRatVec_apply]
        · exact Int.cast_zero
      have ht_coord : t (malcevCoord n r padInt) =
          π ((List.ofFn fun i : Fin n ↦ g i ^ x i).prod) := by
        rw [malcevCoord_padInt_eq_prod hr1 x, map_list_prod, map_list_prod,
          List.map_ofFn, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
        rw [Function.comp_apply, Function.comp_apply, map_zpow, map_zpow, freeNilpotentLift_gen]
      have hmem_N : (List.ofFn fun i : Fin n ↦ g i ^ x i).prod ∈ N ↔
          malcevCoord n r padInt ∈ K := by
        change (List.ofFn fun i : Fin n ↦ g i ^ x i).prod ∈ N ↔
          t (malcevCoord n r padInt) = 1
        rw [ht_coord]
        exact (QuotientGroup.eq_one_iff _).symm
      rw [hmem_N, malcevCoord_mem_iff_culturalMorphism hf_set padInt, hpad_cast]
      refine forall_congr' fun j ↦ ?_
      have hev := hP_eval j (intToRatVec x)
      simp only [Function.comp_apply] at hev
      rw [hev]

end Theorem91

end Papers.arxiv_2406_02526
