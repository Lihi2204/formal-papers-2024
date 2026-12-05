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


public import Papers.arxiv_2405_03552.Equivariance

/-!
# Divisor-Pair Inequality Characterization and Injectivity/Surjectivity Criteria

This module formalizes the first part of Section 3 of Anton Shakov, *Polynomials in
$\mathbf{Z}[x]$ whose divisors are enumerated by $SL_2(\mathbf{N}_0)$* (`arXiv:2405.03552v1`),
establishing the partial inverse `sBarInv`, the separate injectivity and surjectivity criteria for
`$\hat{F}_f$`, the cubic injectivity counterexample
`$X^3 - 10X + 1$`, the divisor-pair inequality characterization of enumerability, and the sharp
equality criterion (`min_eq_snd_iff`).

## Main declarations

* `sBarInv`, `sBarInv_sBar`, `sBar_sBarInv`, `sBarInv_mem_divisorPairs`.
* `injective_FHatDiv_iff_disjoint`, `injective_FHatDiv_of_lt_max`, `surjective_FHatDiv_iff`,
  `cubic_injective_counterexample`.
* `divisor_pair_bounds_of_isEnumerable`, `isEnumerable_iff_divisor_pair_bounds`,
  `lt_natAbs_eval_of_pos`, `min_eq_snd_iff`.

## Source correspondence

* Section 3: Remark on `$\bar{S}^{-1}$` and
  `$\bar{c}_f^{-1}$` (`sBarInv`, `sBarInv_sBar`, `sBar_sBarInv`), `\label{maincondition}`
  (`isEnumerable_iff_divisor_pair_bounds`), `\label{onto, one-to-one}` (`surjective_FHatDiv_iff`,
  `injective_FHatDiv_of_lt_max`, `injective_FHatDiv_iff_disjoint`,
  `cubic_injective_counterexample`), and the equality note (`min_eq_snd_iff`).

## Formalization Notes

* Section 3 (`arXiv:2405.03552v1`, Remark `\label{onto, one-to-one}`, line 857): the surjectivity
  characterization holds in both directions (`surjective_FHatDiv_iff`) and `$n < \max(m, |f(n)|/m)$`
  on `$\mathrm{Im}(\hat{F}_f)$` implies injectivity (`injective_FHatDiv_of_lt_max`), but the
  converse fails when `$\hat{F}_f$` is not surjective: for `$f(X) = X^3 - 10X + 1$` (nonvanishing
  on `$\mathbb{N}_0$` with `$f(0) = 1$`), `$\hat{F}_f$` is globally injective on
  `$SL_2(\mathbb{N}_0)$`, yet `$(1, 3) = \hat{F}_f(S^3) \in \mathrm{Im}(\hat{F}_f)$`
  satisfies `$\max(1, |f(3)|/1) = 2 < 3$` (`cubic_injective_counterexample`). Injectivity is
  characterized sharply by disjointness of `$\bar{S}(\mathrm{Im}(\hat{F}_f))$` and
  `$\bar{T}_f(\mathrm{Im}(\hat{F}_f))$` (`injective_FHatDiv_iff_disjoint`).
* Section 3 (`arXiv:2405.03552v1`, line 864): on `$\mathcal{D}_f \setminus \{(1, 0)\}$` for
  enumerable `$f$`, equality `$\min(m, |f(n)|/m) = n$` holds not only at `$(1, 1)$` (where
  `$m = n$`) but also at its complement `$(|f(1)|, 1)$` (where `$|f(1)|/m = 1 = n$`,
  `min_eq_snd_iff`).
-/

public section

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial
section MainConditionAndCriteria

/-- Partial inverse $\bar{S}^{-1}(m, n) = (m, n - m)$ of `sBar` on pairs with `m ≤ n`. -/
def sBarInv (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 - p.1)

/-- Definitional unfolding of `sBarInv`. -/
theorem sBarInv_def (p : ℕ × ℕ) : sBarInv p = (p.1, p.2 - p.1) := by rfl

@[simp, grind =]
theorem sBarInv_fst (p : ℕ × ℕ) : (sBarInv p).1 = p.1 := by rfl

@[simp, grind =]
theorem sBarInv_snd (p : ℕ × ℕ) : (sBarInv p).2 = p.2 - p.1 := by rfl

@[simp, grind =]
theorem sBarInv_mk (m n : ℕ) : sBarInv (m, n) = (m, n - m) := by rfl

@[simp, grind =]
theorem sBarInv_sBar (p : ℕ × ℕ) : sBarInv (sBar p) = p := by
  ext <;> simp

/-- Right-inverse identity `sBar (sBarInv p) = p` when `p.1 ≤ p.2`. -/
theorem sBar_sBarInv {p : ℕ × ℕ} (h : p.1 ≤ p.2) : sBar (sBarInv p) = p := by
  ext <;> simp; omega

/-- If `p ∈ divisorPairs f` and `p.1 ≤ p.2`, then `sBarInv p ∈ divisorPairs f`. -/
theorem sBarInv_mem_divisorPairs {f : ℤ[X]} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hle : p.1 ≤ p.2) : sBarInv p ∈ divisorPairs f := by
  rw [mem_divisorPairs_iff] at hp ⊢
  rw [sBarInv_def]
  dsimp only
  have hdiff : (p.1 : ℤ) ∣ f.eval (p.2 : ℤ) - f.eval ((p.2 - p.1 : ℕ) : ℤ) := by
    have heq : (p.2 : ℤ) - ((p.2 - p.1 : ℕ) : ℤ) = (p.1 : ℤ) := by omega
    simpa [heq] using sub_dvd_eval_sub (p.2 : ℤ) ((p.2 - p.1 : ℕ) : ℤ) f
  simpa using dvd_sub hp hdiff

/-- `sBar` is injective on `ℕ × ℕ`. -/
theorem sBar_injective : Function.Injective sBar := fun p q h ↦ by
  rw [← sBarInv_sBar p, ← sBarInv_sBar q, h]

/-- When `f` is nonvanishing on `ℕ`, `tBar f` is injective on `divisorPairs f`. -/
theorem tBar_injective_on_divisorPairs {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    {p q : ℕ × ℕ} (hp : p ∈ divisorPairs f) (hq : q ∈ divisorPairs f)
    (h : tBar f p = tBar f q) : p = q := by
  have hsp : sBar (cBar f p) ∈ divisorPairs f :=
    sBar_mem_divisorPairs (cBar_mem_divisorPairs hp (fst_ne_zero_of_mem_divisorPairs hp (hf p.2)))
  have hsq : sBar (cBar f q) ∈ divisorPairs f :=
    sBar_mem_divisorPairs (cBar_mem_divisorPairs hq (fst_ne_zero_of_mem_divisorPairs hq (hf q.2)))
  have hc : cBar f p = cBar f q := sBar_injective (by
    rw [← cBar_cBar_eq hsp (hf _), ← cBar_cBar_eq hsq (hf _), ← tBar_def, ← tBar_def, h])
  rw [← cBar_cBar_eq hp (hf p.2), ← cBar_cBar_eq hq (hf q.2), hc]

private lemma snd_pos_and_le_of_genS_mul {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (B : SpecialLinearNat) :
    0 < (FHat f (genS * B)).2 ∧ (FHat f (genS * B)).1 ≤ (FHat f (genS * B)).2 := by
  rw [FHat_genS_mul]
  have hpos := Nat.pos_of_ne_zero
    (fst_ne_zero_of_mem_divisorPairs (FHat_mem_divisorPairs hf B) (hf _))
  simp only [sBar_fst, sBar_snd]
  omega

private lemma snd_pos_and_cBar_le_of_genT_mul {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (B : SpecialLinearNat) :
    0 < (FHat f (genT * B)).2 ∧
      ((f.eval ((FHat f (genT * B)).2 : ℤ)).natAbs / (FHat f (genT * B)).1) ≤
        (FHat f (genT * B)).2 := by
  have hm := FHat_mem_divisorPairs hf B
  have hc_pos := Nat.pos_of_ne_zero (cBar_fst_ne_zero hm (hf _))
  have hs_mem := sBar_mem_divisorPairs
    (cBar_mem_divisorPairs hm (fst_ne_zero_of_mem_divisorPairs hm (hf _)))
  have hinv := cBar_cBar_eq hs_mem (hf _)
  rw [FHat_genT_mul, tBar_def]
  have h1 : (cBar f (cBar f (sBar (cBar f (FHat f B))))).1 = (cBar f (FHat f B)).1 := by
    rw [hinv, sBar_fst]
  simp only [cBar_fst, cBar_snd, sBar_snd] at h1 hc_pos ⊢
  omega

/-- Exact disjointness characterization of injectivity of `FHatDiv f hf`: `FHatDiv f hf` is
injective if and only if `sBar '' Set.range (FHat f)` and `tBar f '' Set.range (FHat f)` are
disjoint. -/
theorem injective_FHatDiv_iff_disjoint {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) :
    Function.Injective (FHatDiv f hf) ↔
      Disjoint (sBar '' Set.range (FHat f)) (tBar f '' Set.range (FHat f)) := by
  constructor
  · intro hinj
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨B₁, rfl⟩, rfl⟩ ⟨_, ⟨B₂, rfl⟩, h2⟩
    have heq : FHatDiv f hf (genS * B₁) = FHatDiv f hf (genT * B₂) :=
      Subtype.ext (by simpa using h2.symm)
    exact not_exists_genS_mul_and_genT_mul (genS * B₁) ⟨⟨B₁, rfl⟩, ⟨B₂, hinj heq⟩⟩
  · intro hdisj A₁ A₂ h12
    have hFA : FHat f A₁ = FHat f A₂ := by simpa using congrArg Subtype.val h12
    suffices ∀ w₁ w₂ : FreeMonoid Bool,
        FHat f (freeMonoidEquiv w₁) = FHat f (freeMonoidEquiv w₂) → w₁ = w₂ by
      simpa using congrArg freeMonoidEquiv
        (this (freeMonoidEquiv.symm A₁) (freeMonoidEquiv.symm A₂) (by simpa using hFA))
    intro w₁
    induction w₁ using FreeMonoid.inductionOn' with
    | one =>
      intro w₂ hw
      induction w₂ using FreeMonoid.inductionOn' with
      | one => rfl
      | of_mul b₂ u₂ _ =>
        exfalso
        cases b₂
        · have hpos := (snd_pos_and_le_of_genS_mul hf (freeMonoidEquiv u₂)).1
          simp only [map_one, FHat_one, map_mul, freeMonoidEquiv_of_false] at hw
          rw [← hw] at hpos; simp at hpos
        · have hpos := (snd_pos_and_cBar_le_of_genT_mul hf (freeMonoidEquiv u₂)).1
          simp only [map_one, FHat_one, map_mul, freeMonoidEquiv_of_true] at hw
          rw [← hw] at hpos; simp at hpos
    | of_mul b₁ u₁ ih =>
      intro w₂ hw
      induction w₂ using FreeMonoid.inductionOn' with
      | one =>
        exfalso
        cases b₁
        · have hpos := (snd_pos_and_le_of_genS_mul hf (freeMonoidEquiv u₁)).1
          simp only [map_one, FHat_one, map_mul, freeMonoidEquiv_of_false] at hw
          rw [hw] at hpos; simp at hpos
        · have hpos := (snd_pos_and_cBar_le_of_genT_mul hf (freeMonoidEquiv u₁)).1
          simp only [map_one, FHat_one, map_mul, freeMonoidEquiv_of_true] at hw
          rw [hw] at hpos; simp at hpos
      | of_mul b₂ u₂ _ =>
        cases b₁ <;> cases b₂
        · simp only [map_mul, freeMonoidEquiv_of_false, FHat_genS_mul] at hw
          rw [ih u₂ (sBar_injective hw)]
        · exfalso
          simp only [map_mul, freeMonoidEquiv_of_false, freeMonoidEquiv_of_true,
            FHat_genS_mul, FHat_genT_mul] at hw
          exact Set.disjoint_left.mp hdisj ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, hw.symm⟩
        · exfalso
          simp only [map_mul, freeMonoidEquiv_of_false, freeMonoidEquiv_of_true,
            FHat_genS_mul, FHat_genT_mul] at hw
          exact Set.disjoint_left.mp hdisj ⟨_, ⟨_, rfl⟩, hw.symm⟩ ⟨_, ⟨_, rfl⟩, rfl⟩
        · simp only [map_mul, freeMonoidEquiv_of_true, FHat_genT_mul] at hw
          rw [ih u₂ (tBar_injective_on_divisorPairs hf
            (FHat_mem_divisorPairs hf _) (FHat_mem_divisorPairs hf _) hw)]

/-- Sufficiency direction of Remark `\label{onto, one-to-one}` (bullet 1): if every
`p ∈ Set.range (FHat f)` satisfies `p.2 < max p.1 (|f(p.2)| / p.1)`, then `FHatDiv f hf` is
injective. -/
theorem injective_FHatDiv_of_lt_max {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hmax : ∀ p ∈ Set.range (FHat f), p.2 < max p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1)) :
    Function.Injective (FHatDiv f hf) := by
  rw [injective_FHatDiv_iff_disjoint hf, Set.disjoint_left]
  rintro p ⟨_, ⟨B₁, rfl⟩, hS⟩ ⟨_, ⟨B₂, rfl⟩, hT⟩
  have hpS : FHat f (genS * B₁) = p := by simpa using hS
  have hpT : FHat f (genT * B₂) = p := by simpa using hT
  have hle1 := (snd_pos_and_le_of_genS_mul hf B₁).2
  have hle2 := (snd_pos_and_cBar_le_of_genT_mul hf B₂).2
  rw [hpS] at hle1
  rw [hpT] at hle2
  have hlt := hmax p ⟨genS * B₁, hpS⟩
  omega

/-- Surjectivity characterization of Remark `\label{onto, one-to-one}` (bullet 2): for any `f`
nonvanishing on `ℕ`, `FHatDiv f hf` is surjective if and only if every
`p ∈ divisorPairs f \ {(1, 0)}` satisfies `min p.1 (|f(p.2)| / p.1) ≤ p.2`. -/
theorem surjective_FHatDiv_iff {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) :
    Function.Surjective (FHatDiv f hf) ↔
      ∀ p ∈ divisorPairs f, p ≠ (1, 0) → min p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) ≤ p.2 := by
  constructor
  · intro hsurj p hp hne
    obtain ⟨A, hA⟩ := hsurj ⟨p, hp⟩
    have hFA : FHat f A = p := by simpa using congrArg Subtype.val hA
    have hA1 : A ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hFA.symm)
    rcases left_factor_uniqueness hA1 with ⟨⟨B, rfl⟩, _⟩ | ⟨⟨B, rfl⟩, _⟩
    · have hle := (snd_pos_and_le_of_genS_mul hf B).2
      rw [hFA] at hle; omega
    · have hle := (snd_pos_and_cBar_le_of_genT_mul hf B).2
      rw [hFA] at hle; omega
  · intro hmin
    have hf0 : (f.eval 0).natAbs = 1 := by
      have hp0 : ((f.eval 0).natAbs, 0) ∈ divisorPairs f := natAbs_eval_mem_divisorPairs f 0
      have hpos : 0 < (f.eval 0).natAbs := Int.natAbs_pos.mpr (hf 0)
      by_contra hne1
      have hle := hmin _ hp0 (fun h ↦ hne1 (congrArg Prod.fst h))
      dsimp only at hle
      rw [Nat.cast_zero, Nat.div_self hpos] at hle
      omega
    suffices ∀ N : ℕ, ∀ p ∈ divisorPairs f, p.2 = N → ∃ A, FHat f A = p by
      rintro ⟨p, hp⟩
      obtain ⟨A, hA⟩ := this p.2 p hp rfl
      exact ⟨A, Subtype.ext (by simpa using hA)⟩
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro p hp hpN
      by_cases h10 : p = (1, 0)
      · exact ⟨1, by simp [h10]⟩
      · have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero (fst_ne_zero_of_mem_divisorPairs hp (hf p.2))
        have hle := hmin p hp h10
        rcases le_total p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) with hcmp | hcmp
        · have hp1_le : p.1 ≤ p.2 := by rwa [min_eq_left hcmp] at hle
          have hq_mem : sBarInv p ∈ divisorPairs f := sBarInv_mem_divisorPairs hp hp1_le
          obtain ⟨B, hB⟩ := ih (p.2 - p.1) (by omega) (sBarInv p) hq_mem (by simp)
          exact ⟨genS * B, by rw [FHat_genS_mul, hB, sBar_sBarInv hp1_le]⟩
        · have hc_le : (cBar f p).1 ≤ p.2 := by rw [cBar_fst]; rwa [min_eq_right hcmp] at hle
          have hc_pos : 0 < (cBar f p).1 := Nat.pos_of_ne_zero (cBar_fst_ne_zero hp (hf p.2))
          have hc_mem : cBar f p ∈ divisorPairs f :=
            cBar_mem_divisorPairs hp (Nat.ne_of_gt hp1_pos)
          have hq_mem : sBarInv (cBar f p) ∈ divisorPairs f :=
            sBarInv_mem_divisorPairs hc_mem (by simpa using hc_le)
          obtain ⟨B, hB⟩ := ih (p.2 - (cBar f p).1) (by omega) (sBarInv (cBar f p)) hq_mem (by simp)
          refine ⟨SpecialLinearNat.comp (genS * B), ?_⟩
          rw [FHat_comp hf hf0, FHat_genS_mul, hB, sBar_sBarInv (by simpa using hc_le),
            cBar_cBar_eq hp (hf p.2)]

/-- Necessity direction of Proposition `\label{maincondition}`: for any enumerable `f` and any
divisor pair `(m, n) ≠ (1, 0)`, `min m (|f(n)| / m) ≤ n < max m (|f(n)| / m)`. -/
theorem divisor_pair_bounds_of_isEnumerable {f : ℤ[X]} (hf : IsEnumerable f)
    {m n : ℕ} (hmn : (m, n) ∈ divisorPairs f) (hne : (m, n) ≠ (1, 0)) :
    min m ((f.eval (n : ℤ)).natAbs / m) ≤ n ∧ n < max m ((f.eval (n : ℤ)).natAbs / m) := by
  have hf_ne := hf.eval_ne_zero
  have hf0 := hf.natAbs_eval_zero
  have hbij := (isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf
  have hmin := (surjective_FHatDiv_iff hf_ne).mp hbij.2 (m, n) hmn hne
  refine ⟨hmin, ?_⟩
  by_contra hge
  have hm_le : m ≤ n := by omega
  have hc_le : (cBar f (m, n)).1 ≤ n := by rw [cBar_mk]; dsimp; omega
  obtain ⟨B₁, hB₁⟩ := hbij.2 ⟨sBarInv (m, n), sBarInv_mem_divisorPairs hmn hm_le⟩
  have hc_mem : cBar f (m, n) ∈ divisorPairs f :=
    cBar_mem_divisorPairs hmn (fst_ne_zero_of_mem_divisorPairs hmn (hf_ne n))
  obtain ⟨B₂, hB₂⟩ := hbij.2 ⟨sBarInv (cBar f (m, n)),
    sBarInv_mem_divisorPairs hc_mem (by simpa using hc_le)⟩
  have hFB₁ : FHat f B₁ = sBarInv (m, n) := by simpa using congrArg Subtype.val hB₁
  have hFB₂ : FHat f B₂ = sBarInv (cBar f (m, n)) := by simpa using congrArg Subtype.val hB₂
  have hS : FHat f (genS * B₁) = (m, n) := by
    rw [FHat_genS_mul, hFB₁, sBar_sBarInv hm_le]
  have hT : FHat f (genT * SpecialLinearNat.comp B₂) = (m, n) := by
    rw [genT_mul_eq_comp_genS_comp, SpecialLinearNat.comp_comp, FHat_comp hf_ne hf0,
      FHat_genS_mul, hFB₂, sBar_sBarInv (by simpa using hc_le), cBar_cBar_eq hmn (hf_ne n)]
  exact Set.disjoint_left.mp ((injective_FHatDiv_iff_disjoint hf_ne).mp hbij.1)
    ⟨_, ⟨B₁, rfl⟩, by simpa using hS⟩
    ⟨_, ⟨SpecialLinearNat.comp B₂, rfl⟩, by simpa using hT⟩

/-- **Proposition `\label{maincondition}`**: a polynomial `f : ℤ[X]` nonvanishing on `ℕ` is
enumerable if and only if every `(m, n) ∈ divisorPairs f \ {(1, 0)}` satisfies
`min m (|f(n)| / m) ≤ n < max m (|f(n)| / m)`. -/
theorem isEnumerable_iff_divisor_pair_bounds {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) :
    IsEnumerable f ↔
      ∀ p ∈ divisorPairs f, p ≠ (1, 0) →
        min p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) ≤ p.2 ∧
          p.2 < max p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) := by
  constructor
  · intro henum p hp hne
    exact divisor_pair_bounds_of_isEnumerable henum hp hne
  · intro hbounds
    rw [isEnumerable_iff_bijective_FHatDiv hf]
    refine ⟨injective_FHatDiv_of_lt_max hf ?_,
      (surjective_FHatDiv_iff hf).mpr fun p hp hne ↦ (hbounds p hp hne).1⟩
    rintro p ⟨A, rfl⟩
    by_cases h10 : FHat f A = (1, 0)
    · rw [h10]; simp
    · exact (hbounds (FHat f A) (FHat_mem_divisorPairs hf A) h10).2

/-- For any enumerable polynomial `f` and any `n ≥ 1`, `n < |f(n)|`. -/
theorem lt_natAbs_eval_of_pos {f : ℤ[X]} (hf : IsEnumerable f) {n : ℕ} (hn : 1 ≤ n) :
    n < (f.eval (n : ℤ)).natAbs := by
  have hm_pos : 0 < (f.eval (n : ℤ)).natAbs := Int.natAbs_pos.mpr (hf.eval_ne_zero n)
  have hne : ((f.eval (n : ℤ)).natAbs, n) ≠ (1, 0) := fun h ↦ by
    have := congrArg Prod.snd h; omega
  have hlt := (divisor_pair_bounds_of_isEnumerable hf (natAbs_eval_mem_divisorPairs f n) hne).2
  rw [Nat.div_self hm_pos] at hlt; omega

/-- Sharp characterization of equality in the lower bound of Proposition `\label{maincondition}`:
for enumerable `f` and `p ∈ divisorPairs f \ {(1, 0)}`, `min p.1 (|f(p.2)| / p.1) = p.2` holds if
and only if `p = (1, 1)` or `p = (|f(1)|, 1)`. -/
theorem min_eq_snd_iff {f : ℤ[X]} (hf : IsEnumerable f) {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hne : p ≠ (1, 0)) :
    min p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) = p.2 ↔
      p = (1, 1) ∨ p = ((f.eval 1).natAbs, 1) := by
  have hf_ne := hf.eval_ne_zero
  have hf0 := hf.natAbs_eval_zero
  constructor
  · intro heq
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero (fst_ne_zero_of_mem_divisorPairs hp (hf_ne p.2))
    have hc_pos : 0 < (cBar f p).1 := Nat.pos_of_ne_zero (cBar_fst_ne_zero hp (hf_ne p.2))
    rw [cBar_fst] at hc_pos
    have hp2_pos : 1 ≤ p.2 := by omega
    have hdvd_n : (p.2 : ℤ) ∣ f.eval (p.2 : ℤ) := by
      rcases min_choice p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) with hmin | hmin
      · rw [hmin] at heq
        have hp' := mem_divisorPairs_iff.mp hp
        rwa [heq] at hp'
      · rw [hmin] at heq
        have hc_mem := cBar_mem_divisorPairs hp (Nat.ne_of_gt hp1_pos)
        rw [mem_divisorPairs_iff, cBar_fst, cBar_snd, heq] at hc_mem
        exact hc_mem
    have hdvd_0 : (p.2 : ℤ) ∣ f.eval 0 := by
      have hdiff : (p.2 : ℤ) ∣ f.eval (p.2 : ℤ) - f.eval 0 := by
        simpa using sub_dvd_eval_sub (p.2 : ℤ) 0 f
      simpa using dvd_sub hdvd_n hdiff
    have hp2_eq1 : p.2 = 1 :=
      Nat.dvd_one.mp (hf0 ▸ Int.natCast_dvd.mp hdvd_0)
    rcases p with ⟨m, n⟩
    dsimp only at hp2_eq1 heq
    subst hp2_eq1
    rw [Nat.cast_one] at heq
    rcases min_choice m ((f.eval 1).natAbs / m) with hmin | hmin
    · rw [hmin] at heq; exact Or.inl (by simp [heq])
    · rw [hmin] at heq
      have hmul := mul_cBar_fst_eq hp
      simp only [cBar_fst, Nat.cast_one, heq, mul_one] at hmul
      exact Or.inr (by simp [hmul])
  · rintro (rfl | rfl)
    · have hgt := lt_natAbs_eval_of_pos hf (n := 1) le_rfl
      simp only [Nat.cast_one, Nat.div_one] at hgt ⊢
      omega
    · have hgt := lt_natAbs_eval_of_pos hf (n := 1) le_rfl
      simp only [Nat.cast_one] at hgt ⊢
      rw [Nat.div_self (by omega)]
      omega

/-- Counterexample for the converse of Remark `\label{onto, one-to-one}` (bullet 1): the cubic
`f(X) = X ^ 3 - 10 * X + 1` is nonvanishing on `ℕ` with `f(0) = 1` and its canonical map
`FHatDiv` is globally injective, yet `(1, 3) = FHat f (genS ^ 3)` satisfies
`3 ≥ max 1 (|f(3)| / 1) = 2`. -/
theorem cubic_injective_counterexample :
    ∃ (f : ℤ[X]) (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0),
      f.eval 0 = 1 ∧
        Function.Injective (FHatDiv f hf) ∧
        (1, 3) ∈ Set.range (FHat f) ∧
        ¬ ((3 : ℕ) < max 1 ((f.eval 3).natAbs / 1)) := by
  let f : ℤ[X] := X ^ 3 - C 10 * X + 1
  have hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0 := by
    intro n
    rcases n with _ | _ | _ | _ | k
    · simp [f]
    · simp [f]
    · simp [f]
    · simp [f]
    · simp only [f, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
      have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
      intro h0
      push_cast at h0
      nlinarith [sq_nonneg (k : ℤ)]
  have hgt_sq : ∀ n : ℕ, 4 ≤ n → n ^ 2 < (f.eval (n : ℤ)).natAbs := by
    intro n hn
    have hev : f.eval (n : ℤ) = (n : ℤ) ^ 3 - 10 * (n : ℤ) + 1 := by simp [f]
    have hn' : (4 : ℤ) ≤ n := by exact_mod_cast hn
    have hpos : (n : ℤ) ^ 2 < f.eval (n : ℤ) := by
      rw [hev]
      have : (n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 10 * (n : ℤ) + 1 =
          ((n : ℤ) - 4) * ((n : ℤ) ^ 2 + 3 * (n : ℤ) + 2) + 9 := by ring
      nlinarith
    zify
    rw [abs_of_nonneg (by nlinarith)]
    exact hpos
  have hsmall : ∀ A : SpecialLinearNat, (FHat f A).2 ≤ 3 →
      FHat f A ∈ ({(1, 0), (1, 1), (8, 1), (1, 2), (11, 2), (1, 3), (2, 3)} : Set (ℕ × ℕ)) := by
    suffices ∀ w : FreeMonoid Bool, (FHat f (freeMonoidEquiv w)).2 ≤ 3 →
        FHat f (freeMonoidEquiv w) ∈
          ({(1, 0), (1, 1), (8, 1), (1, 2), (11, 2), (1, 3), (2, 3)} : Set (ℕ × ℕ)) by
      intro A hA; simpa using this (freeMonoidEquiv.symm A) (by simpa using hA)
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => intro _; simp
    | of_mul b u ih =>
      intro hle
      cases b
      · simp only [map_mul, freeMonoidEquiv_of_false, FHat_genS_mul] at hle ⊢
        have hu_le : (FHat f (freeMonoidEquiv u)).2 ≤ 3 := by
          rw [sBar_snd] at hle; exact le_trans (Nat.le_add_left _ _) hle
        (rcases ih hu_le with h | h | h | h | h | h | h <;>
          (rw [h] at hle ⊢; norm_num [sBar_def] at hle)) <;>
          norm_num [sBar_def, Set.mem_insert_iff]
      · simp only [map_mul, freeMonoidEquiv_of_true, FHat_genT_mul] at hle ⊢
        have hu_le : (FHat f (freeMonoidEquiv u)).2 ≤ 3 := by
          rw [tBar_snd] at hle; exact le_trans (Nat.le_add_left _ _) hle
        (rcases ih hu_le with h | h | h | h | h | h | h <;>
          (rw [h] at hle ⊢; norm_num [f, tBar_def, cBar_def, sBar_def] at hle)) <;>
          norm_num [f, tBar_def, cBar_def, sBar_def, Set.mem_insert_iff]
  refine ⟨f, hf, by simp [f], ?_, ⟨genS ^ 3, by simp⟩, by simp [f]⟩
  rw [injective_FHatDiv_iff_disjoint hf, Set.disjoint_left]
  rintro p ⟨_, ⟨B₁, rfl⟩, hS⟩ ⟨_, ⟨B₂, rfl⟩, hT⟩
  have hpS : FHat f (genS * B₁) = p := by simpa using hS
  have hpT : FHat f (genT * B₂) = p := by simpa using hT
  by_cases hp3 : p.2 ≤ 3
  · have hB1_le : (FHat f B₁).2 ≤ 3 := by
      rw [← hpS, FHat_genS_mul, sBar_snd] at hp3
      exact le_trans (Nat.le_add_left _ _) hp3
    have hB2_le : (FHat f B₂).2 ≤ 3 := by
      rw [← hpT, FHat_genT_mul, tBar_snd] at hp3
      exact le_trans (Nat.le_add_left _ _) hp3
    rw [FHat_genS_mul] at hpS
    rw [FHat_genT_mul] at hpT
    rcases hsmall B₁ hB1_le with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hsmall B₂ hB2_le with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
      (rw [h1] at hpS; rw [h2] at hpT; rw [← hpS] at hpT;
       norm_num [f, tBar_def, cBar_def, sBar_def] at hpT)
  · have hp4 : 4 ≤ p.2 := by omega
    have h1 := (snd_pos_and_le_of_genS_mul hf B₁).2
    have h2 := (snd_pos_and_cBar_le_of_genT_mul hf B₂).2
    rw [hpS] at h1
    rw [hpT] at h2
    have hmem : p ∈ divisorPairs f := hpS ▸ FHat_mem_divisorPairs hf (genS * B₁)
    have hmul := mul_cBar_fst_eq hmem
    rw [cBar_fst] at hmul
    have hprod_le : p.1 * ((f.eval (p.2 : ℤ)).natAbs / p.1) ≤ p.2 ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h1 h2
    have hgt := hgt_sq p.2 hp4
    omega

end MainConditionAndCriteria

end Papers.arxiv_2405_03552
