module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.Defs

/-!
# Caps, Orthogovality, Mutual Orthogovality, and Orthomorphisms

Core incidence predicates and orthomorphism properties for Mark Saaltink,
*Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».AffineSpaceOn.IsCap`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsKOrthogoval`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsOrthogoval`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsMutuallyKOrthogoval`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsMutuallyOrthogoval`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsKOrthomorphism`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsOrthomorphism`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.IsOrthomorphismFun`.
- `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsCap`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsKOrthogoval`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsOrthogoval`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsMutuallyKOrthogoval`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsMutuallyOrthogoval`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsOrthomorphism`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.IsOrthomorphismFun`.

## Source correspondence

- `higher-dimensions.tex`:
  - Section 1 (`\label{main-def}`): `IsOrthogoval`, `IsCap`, `isOrthogoval_iff_forall_lines_isCap`.
  - Section 2 ($k$-orthogovality): `IsKOrthogoval`, `IsMutuallyKOrthogoval`.
  - Section 3 (`\label{lemma:orthomorphism-basic}`): `IsOrthomorphism`, `IsOrthomorphismFun`,
    `isOrthomorphism_iff_smul_isOrthogoval`, `smul_isOrthogoval_iff_mul_smul_isOrthogoval`,
    `isOrthomorphism_inv_iff`, `pairwise_isOrthogoval_pow_smul`,
    `exists_finset_isMutuallyOrthogoval_pow_smul`.

-/

@[expose] public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization

/-! ### Private Helpers -/

private lemma finite_and_ncard_le_iff_three {α : Type*} {s : Set α} :
    (s.Finite ∧ s.ncard ≤ 2) ↔
      ¬ ∃ x y z, x ∈ s ∧ y ∈ s ∧ z ∈ s ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · rintro ⟨hfin, hle⟩ ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
    have hgt := (Set.two_lt_ncard_iff hfin).mpr ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩; omega
  · intro hno
    by_cases hfin : s.Finite
    · refine ⟨hfin, ?_⟩
      by_contra hgt; push Not at hgt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).mp hgt
      exact hno ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
    · exfalso
      obtain ⟨t, htsub, -, htcard⟩ := Set.Infinite.exists_subset_ncard_eq hfin 3
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.mp htcard
      exact hno ⟨x, y, z, htsub (by simp), htsub (by simp), htsub (by simp), hxy, hxz, hyz⟩

private lemma finite_and_ncard_image_inter_iff {X Y : Type*} (f : X ≃ Y)
    (A B : Set X) (k : ℕ) :
    ((f '' A ∩ f '' B).Finite ∧ (f '' A ∩ f '' B).ncard ≤ k) ↔
      ((A ∩ B).Finite ∧ (A ∩ B).ncard ≤ k) := by
  rw [← Set.image_inter f.injective, Set.finite_image_iff f.injective.injOn,
    Set.ncard_image_of_injective _ f.injective]

private lemma forall_image_inter_iff {X Y : Type*} (f : X ≃ Y)
    (L₁ L₂ : Set (Set X)) (k : ℕ) :
    (∀ u₁ ∈ (Set.image f) '' L₁, ∀ u₂ ∈ (Set.image f) '' L₂,
        (u₁ ∩ u₂).Finite ∧ (u₁ ∩ u₂).ncard ≤ k) ↔
      (∀ l₁ ∈ L₁, ∀ l₂ ∈ L₂, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k) := by
  refine ⟨fun h l₁ hl₁ l₂ hl₂ ↦ (finite_and_ncard_image_inter_iff f l₁ l₂ k).mp
    (h (f '' l₁) ⟨l₁, hl₁, rfl⟩ (f '' l₂) ⟨l₂, hl₂, rfl⟩), ?_⟩
  rintro h _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
  exact (finite_and_ncard_image_inter_iff f l₁ l₂ k).mpr (h l₁ hl₁ l₂ hl₂)

private noncomputable def finsetOfPairwiseIrrefl {α : Type*} {R : α → α → Prop} {m : ℕ}
    (F : Fin m → α) (hpair : Pairwise (fun i j ↦ R (F i) (F j)))
    (hirr : ∀ i, ¬ R (F i) (F i)) : Finset α :=
  Finset.univ.map ⟨F, fun i j hij ↦ by
    by_contra hne
    have hrel : R (F i) (F j) := hpair hne
    exact hirr i (hij ▸ hrel)⟩

private lemma spec_finsetOfPairwiseIrrefl {α : Type*} {R : α → α → Prop} {m : ℕ}
    (F : Fin m → α) (hpair : Pairwise (fun i j ↦ R (F i) (F j)))
    (hirr : ∀ i, ¬ R (F i) (F i)) :
    (finsetOfPairwiseIrrefl F hpair hirr).card = m ∧
      ((finsetOfPairwiseIrrefl F hpair hirr : Finset α) : Set α) = Set.range F ∧
      ((finsetOfPairwiseIrrefl F hpair hirr : Finset α) : Set α).Pairwise R := by
  refine ⟨by simp [finsetOfPairwiseIrrefl], ?_, ?_⟩
  · ext x; simp only [finsetOfPairwiseIrrefl, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Set.mem_range]; rfl
  · rintro _ hxi _ hxj hne
    simp only [finsetOfPairwiseIrrefl, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hxi hxj
    obtain ⟨i, rfl⟩ := hxi; obtain ⟨j, rfl⟩ := hxj
    exact hpair (fun hij ↦ hne (congrArg F hij))

private lemma pairwise_rel_pow_smul {X α : Type*} [MulAction (Equiv.Perm X) α]
    (Rel : α → α → Prop) (hsym : ∀ {a b}, Rel a b → Rel b a)
    (hsmul : ∀ (g : Equiv.Perm X) {a b}, Rel (g • a) (g • b) ↔ Rel a b)
    {S : α} {f : Equiv.Perm X} {n : ℕ} (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → Rel ((f ^ i) • S) S)
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) : Rel ((f ^ i) • S) ((f ^ j) • S) := by
  have horth : Rel ((f ^ (j - i)) • S) S := h (j - i) (by omega) (by omega)
  have hmul : f ^ i * f ^ (j - i) = f ^ j := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hsh := hsym ((hsmul (f ^ i)).mpr horth)
  rwa [← mul_smul, hmul] at hsh

private lemma exists_finset_pow_smul {X α : Type*} [MulAction (Equiv.Perm X) α]
    (Rel : α → α → Prop) (hsym : ∀ {a b}, Rel a b → Rel b a)
    (hsmul : ∀ (g : Equiv.Perm X) {a b}, Rel (g • a) (g • b) ↔ Rel a b)
    {S : α} {f : Equiv.Perm X} {n : ℕ} (hirr : ¬ Rel S S)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → Rel ((f ^ i) • S) S) :
    ∃ calS : Finset α, calS.card = n + 1 ∧
      (calS : Set α) = { T | ∃ i ≤ n, (f ^ i) • S = T } ∧ (calS : Set α).Pairwise Rel := by
  let F : Fin (n + 1) → α := fun k ↦ (f ^ (k : ℕ)) • S
  have hpair : Pairwise (fun a b : Fin (n + 1) ↦ Rel (F a) (F b)) := fun a b hab ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact pairwise_rel_pow_smul Rel hsym hsmul h hlt (Nat.le_of_lt_succ b.2)
    · exact hsym (pairwise_rel_pow_smul Rel hsym hsmul h hgt (Nat.le_of_lt_succ a.2))
  have hirrF : ∀ k : Fin (n + 1), ¬ Rel (F k) (F k) := fun k hk ↦
    hirr ((hsmul (f ^ (k : ℕ))).mp hk)
  refine ⟨finsetOfPairwiseIrrefl F hpair hirrF, ?_⟩
  obtain ⟨h1, h2, h3⟩ := spec_finsetOfPairwiseIrrefl F hpair hirrF
  refine ⟨h1, h2.trans ?_, h3⟩
  ext T; simp only [Set.mem_range, Set.mem_ofPred_eq, F]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.le_of_lt_succ k.2, hk⟩,
    fun ⟨i, hi, hiT⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hiT⟩⟩


/-! ### 3. Caps, ($k$-)Orthogovality, Mutual Orthogovality, and Orthomorphisms -/

namespace AffineSpaceOn

section Orthogovality

variable {K : Type*} [DivisionRing K] {d : ℕ} {X Y : Type*}

/-- A subset `C : Set X` is a *cap* in `S : AffineSpaceOn K d X` if every line of `S` meets `C`
in a finite set of at most $2$ points. -/
def IsCap (S : AffineSpaceOn K d X) (C : Set X) : Prop :=
  ∀ l ∈ S.lines, (C ∩ l).Finite ∧ (C ∩ l).ncard ≤ 2

lemma isCap_def (S : AffineSpaceOn K d X) (C : Set X) :
    S.IsCap C = ∀ l ∈ S.lines, (C ∩ l).Finite ∧ (C ∩ l).ncard ≤ 2 := rfl

@[grind =] lemma isCap_iff {S : AffineSpaceOn K d X} {C : Set X} :
    S.IsCap C ↔ ∀ l ∈ S.lines, (C ∩ l).Finite ∧ (C ∩ l).ncard ≤ 2 := Iff.rfl

lemma isCap_iff_of_finite [Finite X] {S : AffineSpaceOn K d X} {C : Set X} :
    S.IsCap C ↔ ∀ l ∈ S.lines, (C ∩ l).ncard ≤ 2 :=
  forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

/-- No-three-collinear-points characterization of `AffineSpaceOn.IsCap`. -/
theorem isCap_iff_forall_three_not_collinear {S : AffineSpaceOn K d X} {C : Set X} :
    S.IsCap C ↔
      ¬ ∃ x y z, x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ l ∈ S.lines, x ∈ l ∧ y ∈ l ∧ z ∈ l := by
  rw [isCap_iff]; simp_rw [finite_and_ncard_le_iff_three]
  exact ⟨by rintro h ⟨x, y, z, hxC, hyC, hzC, hxy, hxz, hyz, l, hl, hxl, hyl, hzl⟩
            exact h l hl ⟨x, y, z, ⟨hxC, hxl⟩, ⟨hyC, hyl⟩, ⟨hzC, hzl⟩, hxy, hxz, hyz⟩,
    by rintro h l hl ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
       exact h ⟨x, y, z, hx.1, hy.1, hz.1, hxy, hxz, hyz, l, hl, hx.2, hy.2, hz.2⟩⟩

@[simp] theorem isCap_map_iff (f : X ≃ Y) {S : AffineSpaceOn K d X} {C : Set X} :
    (S.map f).IsCap (f '' C) ↔ S.IsCap C := by
  rw [isCap_iff, isCap_iff, lines_map]
  exact ⟨fun h l hl ↦ (finite_and_ncard_image_inter_iff f C l 2).mp (h (f '' l) ⟨l, hl, rfl⟩),
    by rintro h _ ⟨l, hl, rfl⟩; exact (finite_and_ncard_image_inter_iff f C l 2).mpr (h l hl)⟩

@[simp] theorem isCap_smul_iff (f : Equiv.Perm X) {S : AffineSpaceOn K d X} {C : Set X} :
    (f • S).IsCap (f '' C) ↔ S.IsCap C := isCap_map_iff f

/-- Two affine spaces `S₁, S₂` on `X` are *$k$-orthogoval* if every line of `S₁` meets every line
of `S₂` in a finite set of at most `k` points. -/
def IsKOrthogoval (k : ℕ) (S₁ S₂ : AffineSpaceOn K d X) : Prop :=
  ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k

lemma isKOrthogoval_def (k : ℕ) (S₁ S₂ : AffineSpaceOn K d X) :
    S₁.IsKOrthogoval k S₂ =
      ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k := rfl

@[grind =] lemma isKOrthogoval_iff {k : ℕ} {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsKOrthogoval k S₂ ↔
      ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k := Iff.rfl

lemma isKOrthogoval_iff_of_finite [Finite X] {k : ℕ} {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsKOrthogoval k S₂ ↔ ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).ncard ≤ k :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

theorem IsKOrthogoval.symm {k : ℕ} {S₁ S₂ : AffineSpaceOn K d X} (h : S₁.IsKOrthogoval k S₂) :
    S₂.IsKOrthogoval k S₁ := fun l₂ hl₂ l₁ hl₁ ↦ by rw [Set.inter_comm]; exact h l₁ hl₁ l₂ hl₂

theorem isKOrthogoval_comm {k : ℕ} {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsKOrthogoval k S₂ ↔ S₂.IsKOrthogoval k S₁ := ⟨IsKOrthogoval.symm, IsKOrthogoval.symm⟩

theorem IsKOrthogoval.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsKOrthogoval k₁ S₂) : S₁.IsKOrthogoval k₂ S₂ :=
  fun l₁ hl₁ l₂ hl₂ ↦ ⟨(h l₁ hl₁ l₂ hl₂).1, (h l₁ hl₁ l₂ hl₂).2.trans hk⟩

@[simp] theorem isKOrthogoval_map_iff (f : X ≃ Y) {k : ℕ} {S₁ S₂ : AffineSpaceOn K d X} :
    (S₁.map f).IsKOrthogoval k (S₂.map f) ↔ S₁.IsKOrthogoval k S₂ := by
  rw [isKOrthogoval_iff, isKOrthogoval_iff, lines_map, lines_map]
  exact forall_image_inter_iff f S₁.lines S₂.lines k

@[simp] theorem isKOrthogoval_smul_iff (f : Equiv.Perm X) {k : ℕ} {S₁ S₂ : AffineSpaceOn K d X} :
    (f • S₁).IsKOrthogoval k (f • S₂) ↔ S₁.IsKOrthogoval k S₂ := isKOrthogoval_map_iff f

/-- With `1 ≤ d` and `k < Nat.card K`, no `S : AffineSpaceOn K d X` is $k$-orthogoval to itself. -/
theorem not_isKOrthogoval_self (S : AffineSpaceOn K d X) (hd : 1 ≤ d)
    {k : ℕ} (hk : k < Nat.card K) : ¬ S.IsKOrthogoval k S := by
  intro h; obtain ⟨l, hl⟩ := S.lines_nonempty_of_one_le hd
  have hle := (h l hl l hl).2; rw [Set.inter_self, ncard_of_mem_lines hl] at hle; omega

/-- Two affine spaces `S₁, S₂` on `X` are *orthogoval* if each line of `S₁` meets each line of
`S₂` in at most $2$ points (`IsKOrthogoval 2`). -/
def IsOrthogoval (S₁ S₂ : AffineSpaceOn K d X) : Prop := S₁.IsKOrthogoval 2 S₂

lemma isOrthogoval_def (S₁ S₂ : AffineSpaceOn K d X) :
    S₁.IsOrthogoval S₂ = S₁.IsKOrthogoval 2 S₂ := rfl

@[grind =] lemma isOrthogoval_iff_isKOrthogoval_two {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ S₁.IsKOrthogoval 2 S₂ := Iff.rfl

lemma isOrthogoval_iff_of_finite [Finite X] {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).ncard ≤ 2 :=
  isKOrthogoval_iff_of_finite

theorem IsOrthogoval.symm {S₁ S₂ : AffineSpaceOn K d X} (h : S₁.IsOrthogoval S₂) :
    S₂.IsOrthogoval S₁ := IsKOrthogoval.symm h

theorem isOrthogoval_comm {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ S₂.IsOrthogoval S₁ := isKOrthogoval_comm

@[simp] theorem isOrthogoval_map_iff (f : X ≃ Y) {S₁ S₂ : AffineSpaceOn K d X} :
    (S₁.map f).IsOrthogoval (S₂.map f) ↔ S₁.IsOrthogoval S₂ := isKOrthogoval_map_iff f

@[simp] theorem isOrthogoval_smul_iff (f : Equiv.Perm X) {S₁ S₂ : AffineSpaceOn K d X} :
    (f • S₁).IsOrthogoval (f • S₂) ↔ S₁.IsOrthogoval S₂ := isKOrthogoval_smul_iff f

/-- Segre cap characterization of orthogovality: `S₁` and `S₂` are orthogoval iff every line of `S₁`
is a cap of `S₂`. -/
theorem isOrthogoval_iff_forall_lines_isCap {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ ∀ l ∈ S₁.lines, S₂.IsCap l := Iff.rfl

/-- With `1 ≤ d` and `2 < Nat.card K`, no affine space is orthogoval to itself. -/
theorem not_isOrthogoval_self (S : AffineSpaceOn K d X) (hd : 1 ≤ d)
    (hK : 2 < Nat.card K) : ¬ S.IsOrthogoval S := S.not_isKOrthogoval_self hd hK

/-- A set `calS` of affine spaces on `X` is *mutually $k$-orthogoval* if distinct members are
$k$-orthogoval. -/
def IsMutuallyKOrthogoval (k : ℕ) (calS : Set (AffineSpaceOn K d X)) : Prop :=
  calS.Pairwise (IsKOrthogoval k)

lemma isMutuallyKOrthogoval_def (k : ℕ) (calS : Set (AffineSpaceOn K d X)) :
    IsMutuallyKOrthogoval k calS = calS.Pairwise (IsKOrthogoval k) := rfl

@[simp, grind =] lemma isMutuallyKOrthogoval_iff {k : ℕ} {calS : Set (AffineSpaceOn K d X)} :
    IsMutuallyKOrthogoval k calS ↔ calS.Pairwise (IsKOrthogoval k) := Iff.rfl

/-- A set `calS` of affine spaces on `X` is *mutually orthogoval* if distinct members are
orthogoval. -/
def IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X)) : Prop := calS.Pairwise IsOrthogoval

lemma isMutuallyOrthogoval_def (calS : Set (AffineSpaceOn K d X)) :
    IsMutuallyOrthogoval calS = calS.Pairwise IsOrthogoval := rfl

@[simp, grind =] lemma isMutuallyOrthogoval_iff {calS : Set (AffineSpaceOn K d X)} :
    IsMutuallyOrthogoval calS ↔ calS.Pairwise IsOrthogoval := Iff.rfl

/-- Constructs a `Finset` of `m` mutually $k$-orthogoval affine spaces from a pairwise
$k$-orthogoval, pointwise irreflexive family `F : Fin m → AffineSpaceOn K d X`. -/
theorem exists_finset_isMutuallyKOrthogoval_of_pairwise {k m : ℕ}
    (F : Fin m → AffineSpaceOn K d X)
    (hpair : Pairwise (fun i j ↦ (F i).IsKOrthogoval k (F j)))
    (hirr : ∀ i, ¬ (F i).IsKOrthogoval k (F i)) :
    ∃ calS : Finset (AffineSpaceOn K d X), calS.card = m ∧
      (calS : Set (AffineSpaceOn K d X)) = Set.range F ∧
      IsMutuallyKOrthogoval k (calS : Set (AffineSpaceOn K d X)) :=
  ⟨finsetOfPairwiseIrrefl F hpair hirr, spec_finsetOfPairwiseIrrefl F hpair hirr⟩

/-- Constructs a `Finset` of `m` mutually orthogoval affine spaces from a pairwise orthogoval,
pointwise irreflexive family `F : Fin m → AffineSpaceOn K d X`. -/
theorem exists_finset_isMutuallyOrthogoval_of_pairwise {m : ℕ}
    (F : Fin m → AffineSpaceOn K d X)
    (hpair : Pairwise (fun i j ↦ (F i).IsOrthogoval (F j)))
    (hirr : ∀ i, ¬ (F i).IsOrthogoval (F i)) :
    ∃ calS : Finset (AffineSpaceOn K d X), calS.card = m ∧
      (calS : Set (AffineSpaceOn K d X)) = Set.range F ∧
      IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X)) :=
  ⟨finsetOfPairwiseIrrefl F hpair hirr, spec_finsetOfPairwiseIrrefl F hpair hirr⟩

/-! ### ($k$-)Orthomorphisms on `AffineSpaceOn` -/

/-- A permutation `f : Equiv.Perm X` is a *$k$-orthomorphism* of `S` if the image of every line
of `S` meets every line of `S` in a finite set of at most `k` points. -/
def IsKOrthomorphism (k : ℕ) (S : AffineSpaceOn K d X) (f : Equiv.Perm X) : Prop :=
  ∀ l₁ ∈ S.lines, ∀ l₂ ∈ S.lines, (f '' l₁ ∩ l₂).Finite ∧ (f '' l₁ ∩ l₂).ncard ≤ k

lemma isKOrthomorphism_def (k : ℕ) (S : AffineSpaceOn K d X) (f : Equiv.Perm X) :
    S.IsKOrthomorphism k f =
      ∀ l₁ ∈ S.lines, ∀ l₂ ∈ S.lines, (f '' l₁ ∩ l₂).Finite ∧ (f '' l₁ ∩ l₂).ncard ≤ k := rfl

@[grind =] lemma isKOrthomorphism_iff {k : ℕ} {S : AffineSpaceOn K d X}
    {f : Equiv.Perm X} : S.IsKOrthomorphism k f ↔
      ∀ l₁ ∈ S.lines, ∀ l₂ ∈ S.lines, (f '' l₁ ∩ l₂).Finite ∧ (f '' l₁ ∩ l₂).ncard ≤ k := Iff.rfl

lemma isKOrthomorphism_iff_of_finite [Finite X] {k : ℕ} {S : AffineSpaceOn K d X}
    {f : Equiv.Perm X} :
    S.IsKOrthomorphism k f ↔ ∀ l₁ ∈ S.lines, ∀ l₂ ∈ S.lines, (f '' l₁ ∩ l₂).ncard ≤ k :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

/-- `f` is a $k$-orthomorphism of `S` iff `f • S` is $k$-orthogoval to `S`. -/
theorem isKOrthomorphism_iff_smul_isKOrthogoval {k : ℕ} {S : AffineSpaceOn K d X}
    {f : Equiv.Perm X} : S.IsKOrthomorphism k f ↔ (f • S).IsKOrthogoval k S := by
  rw [isKOrthomorphism_iff, isKOrthogoval_iff, lines_smul]; simp

/-- Equivariance of $k$-orthogovality under left multiplication in `Equiv.Perm X`. -/
theorem smul_isKOrthogoval_iff_mul_smul_isKOrthogoval {k : ℕ} {S : AffineSpaceOn K d X}
    (f g : Equiv.Perm X) :
    (f • S).IsKOrthogoval k S ↔ ((g * f) • S).IsKOrthogoval k (g • S) := by
  rw [mul_smul, isKOrthogoval_smul_iff]

/-- `f⁻¹` is a $k$-orthomorphism of `S` iff `f` is. -/
@[simp] theorem isKOrthomorphism_inv_iff {k : ℕ} {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsKOrthomorphism k f⁻¹ ↔ S.IsKOrthomorphism k f := by
  rw [isKOrthomorphism_iff_smul_isKOrthogoval, isKOrthomorphism_iff_smul_isKOrthogoval,
    smul_isKOrthogoval_iff_mul_smul_isKOrthogoval f⁻¹ f, mul_inv_cancel, one_smul,
    isKOrthogoval_comm]

/-- A permutation `f : Equiv.Perm X` is an *orthomorphism* of `S` if `f '' l` is a cap of `S`
for every `l ∈ S.lines`. -/
def IsOrthomorphism (S : AffineSpaceOn K d X) (f : Equiv.Perm X) : Prop :=
  ∀ l ∈ S.lines, S.IsCap (f '' l)

lemma isOrthomorphism_def (S : AffineSpaceOn K d X) (f : Equiv.Perm X) :
    S.IsOrthomorphism f = ∀ l ∈ S.lines, S.IsCap (f '' l) := rfl

@[grind =] lemma isOrthomorphism_iff {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ ∀ l ∈ S.lines, S.IsCap (f '' l) := Iff.rfl

lemma isOrthomorphism_iff_isKOrthomorphism_two {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ S.IsKOrthomorphism 2 f := Iff.rfl

/-- Function-level orthomorphism predicate on bare maps `f : X → X`. -/
def IsOrthomorphismFun (S : AffineSpaceOn K d X) (f : X → X) : Prop :=
  Function.Bijective f ∧ ∀ l ∈ S.lines, S.IsCap (f '' l)

lemma isOrthomorphismFun_def (S : AffineSpaceOn K d X) (f : X → X) :
    S.IsOrthomorphismFun f = (Function.Bijective f ∧ ∀ l ∈ S.lines, S.IsCap (f '' l)) := rfl

@[grind =] lemma isOrthomorphismFun_iff {S : AffineSpaceOn K d X} {f : X → X} :
    S.IsOrthomorphismFun f ↔ Function.Bijective f ∧ ∀ l ∈ S.lines, S.IsCap (f '' l) := Iff.rfl

@[simp] theorem isOrthomorphismFun_coe_iff {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphismFun (f : X → X) ↔ S.IsOrthomorphism f := and_iff_right f.bijective

theorem IsOrthomorphismFun.isOrthomorphism_ofBijective {S : AffineSpaceOn K d X} {f : X → X}
    (hf : S.IsOrthomorphismFun f) : S.IsOrthomorphism (Equiv.ofBijective f hf.1) :=
  fun l hl ↦ by simpa [isCap_iff] using hf.2 l hl

/-- `f` is an orthomorphism of `S` iff `f • S` is orthogoval to `S`. -/
theorem isOrthomorphism_iff_smul_isOrthogoval {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ (f • S).IsOrthogoval S := isKOrthomorphism_iff_smul_isKOrthogoval

theorem isOrthomorphism_iff_isOrthogoval_smul {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ S.IsOrthogoval (f • S) :=
  isOrthomorphism_iff_smul_isOrthogoval.trans isOrthogoval_comm

/-- `f • S` is orthogoval to `S` iff `(g * f) • S` is orthogoval to `g • S`. -/
theorem smul_isOrthogoval_iff_mul_smul_isOrthogoval {S : AffineSpaceOn K d X}
    (f g : Equiv.Perm X) : (f • S).IsOrthogoval S ↔ ((g * f) • S).IsOrthogoval (g • S) := by
  rw [mul_smul, isOrthogoval_smul_iff]

/-- `f⁻¹` is an orthomorphism of `S` iff `f` is. -/
@[simp] theorem isOrthomorphism_inv_iff {S : AffineSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f⁻¹ ↔ S.IsOrthomorphism f := isKOrthomorphism_inv_iff

/-- If `f ^ i` is an orthomorphism of `S` for `1 ≤ i ≤ n`, then `(f ^ i) • S` and `(f ^ j) • S`
are orthogoval whenever `i < j ≤ n`. -/
theorem pairwise_isOrthogoval_pow_smul {S : AffineSpaceOn K d X} {f : Equiv.Perm X} {n : ℕ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → S.IsOrthomorphism (f ^ i))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) : ((f ^ i) • S).IsOrthogoval ((f ^ j) • S) :=
  pairwise_rel_pow_smul IsOrthogoval IsOrthogoval.symm (fun g ↦ isOrthogoval_smul_iff g)
    (fun i hi1 hin ↦ isOrthomorphism_iff_smul_isOrthogoval.mp (h i hi1 hin)) hij hjn

/-- When `¬ S.IsOrthogoval S` and `f ^ i` is an orthomorphism for `1 ≤ i ≤ n`, the images
`{(f ^ i) • S | i ≤ n}` form a `Finset` of cardinality `n + 1` that is mutually orthogoval. -/
theorem exists_finset_isMutuallyOrthogoval_pow_smul {S : AffineSpaceOn K d X} {f : Equiv.Perm X}
    {n : ℕ} (hirr : ¬ S.IsOrthogoval S)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → S.IsOrthomorphism (f ^ i)) :
    ∃ calS : Finset (AffineSpaceOn K d X), calS.card = n + 1 ∧
      (calS : Set (AffineSpaceOn K d X)) = { T | ∃ i ≤ n, (f ^ i) • S = T } ∧
      IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X)) :=
  exists_finset_pow_smul IsOrthogoval IsOrthogoval.symm (fun g ↦ isOrthogoval_smul_iff g) hirr
    (fun i hi1 hin ↦ isOrthomorphism_iff_smul_isOrthogoval.mp (h i hi1 hin))

end Orthogovality

end AffineSpaceOn

namespace ProjectiveSpaceOn

section Orthogovality

variable {K : Type*} [DivisionRing K] {d : ℕ} {X Y : Type*}

/-- A subset `C : Set X` is a *cap* in `S : ProjectiveSpaceOn K d X` if every line of `S` meets `C`
in a finite set of at most $2$ points. -/
def IsCap (S : ProjectiveSpaceOn K d X) (C : Set X) : Prop :=
  ∀ l ∈ S.lines, (C ∩ l).Finite ∧ (C ∩ l).ncard ≤ 2

lemma isCap_def (S : ProjectiveSpaceOn K d X) (C : Set X) :
    S.IsCap C = ∀ l ∈ S.lines, (C ∩ l).Finite ∧ (C ∩ l).ncard ≤ 2 := rfl

@[grind =] lemma isCap_iff {S : ProjectiveSpaceOn K d X} {C : Set X} :
    S.IsCap C ↔ ∀ l ∈ S.lines, (C ∩ l).Finite ∧ (C ∩ l).ncard ≤ 2 := Iff.rfl

lemma isCap_iff_of_finite [Finite X] {S : ProjectiveSpaceOn K d X} {C : Set X} :
    S.IsCap C ↔ ∀ l ∈ S.lines, (C ∩ l).ncard ≤ 2 :=
  forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

/-- No-three-collinear-points characterization of `ProjectiveSpaceOn.IsCap`. -/
theorem isCap_iff_forall_three_not_collinear {S : ProjectiveSpaceOn K d X} {C : Set X} :
    S.IsCap C ↔
      ¬ ∃ x y z, x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ l ∈ S.lines, x ∈ l ∧ y ∈ l ∧ z ∈ l := by
  rw [isCap_iff]; simp_rw [finite_and_ncard_le_iff_three]
  exact ⟨by rintro h ⟨x, y, z, hxC, hyC, hzC, hxy, hxz, hyz, l, hl, hxl, hyl, hzl⟩
            exact h l hl ⟨x, y, z, ⟨hxC, hxl⟩, ⟨hyC, hyl⟩, ⟨hzC, hzl⟩, hxy, hxz, hyz⟩,
    by rintro h l hl ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
       exact h ⟨x, y, z, hx.1, hy.1, hz.1, hxy, hxz, hyz, l, hl, hx.2, hy.2, hz.2⟩⟩

@[simp] theorem isCap_map_iff (f : X ≃ Y) {S : ProjectiveSpaceOn K d X} {C : Set X} :
    (S.map f).IsCap (f '' C) ↔ S.IsCap C := by
  rw [isCap_iff, isCap_iff, lines_map]
  exact ⟨fun h l hl ↦ (finite_and_ncard_image_inter_iff f C l 2).mp (h (f '' l) ⟨l, hl, rfl⟩),
    by rintro h _ ⟨l, hl, rfl⟩; exact (finite_and_ncard_image_inter_iff f C l 2).mpr (h l hl)⟩

@[simp] theorem isCap_smul_iff (f : Equiv.Perm X) {S : ProjectiveSpaceOn K d X} {C : Set X} :
    (f • S).IsCap (f '' C) ↔ S.IsCap C := isCap_map_iff f

/-- Two projective spaces `S₁, S₂` on `X` are *$k$-orthogoval* if every line of `S₁` meets every
line of `S₂` in a finite set of at most `k` points. -/
def IsKOrthogoval (k : ℕ) (S₁ S₂ : ProjectiveSpaceOn K d X) : Prop :=
  ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k

lemma isKOrthogoval_def (k : ℕ) (S₁ S₂ : ProjectiveSpaceOn K d X) :
    S₁.IsKOrthogoval k S₂ =
      ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k := rfl

@[grind =] lemma isKOrthogoval_iff {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsKOrthogoval k S₂ ↔
      ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k := Iff.rfl

lemma isKOrthogoval_iff_of_finite [Finite X] {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsKOrthogoval k S₂ ↔ ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).ncard ≤ k :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

theorem IsKOrthogoval.symm {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K d X} (h : S₁.IsKOrthogoval k S₂) :
    S₂.IsKOrthogoval k S₁ := fun l₂ hl₂ l₁ hl₁ ↦ by rw [Set.inter_comm]; exact h l₁ hl₁ l₂ hl₂

theorem isKOrthogoval_comm {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsKOrthogoval k S₂ ↔ S₂.IsKOrthogoval k S₁ := ⟨IsKOrthogoval.symm, IsKOrthogoval.symm⟩

theorem IsKOrthogoval.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsKOrthogoval k₁ S₂) : S₁.IsKOrthogoval k₂ S₂ :=
  fun l₁ hl₁ l₂ hl₂ ↦ ⟨(h l₁ hl₁ l₂ hl₂).1, (h l₁ hl₁ l₂ hl₂).2.trans hk⟩

@[simp] theorem isKOrthogoval_map_iff (f : X ≃ Y) {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (S₁.map f).IsKOrthogoval k (S₂.map f) ↔ S₁.IsKOrthogoval k S₂ := by
  rw [isKOrthogoval_iff, isKOrthogoval_iff, lines_map, lines_map]
  exact forall_image_inter_iff f S₁.lines S₂.lines k

@[simp] theorem isKOrthogoval_smul_iff (f : Equiv.Perm X) {k : ℕ}
    {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (f • S₁).IsKOrthogoval k (f • S₂) ↔ S₁.IsKOrthogoval k S₂ := isKOrthogoval_map_iff f

/-- Two projective spaces `S₁, S₂` on `X` are *orthogoval* if each line of `S₁` meets each line
of `S₂` in at most $2$ points (`IsKOrthogoval 2`). -/
def IsOrthogoval (S₁ S₂ : ProjectiveSpaceOn K d X) : Prop := S₁.IsKOrthogoval 2 S₂

lemma isOrthogoval_def (S₁ S₂ : ProjectiveSpaceOn K d X) :
    S₁.IsOrthogoval S₂ = S₁.IsKOrthogoval 2 S₂ := rfl

@[grind =] lemma isOrthogoval_iff_isKOrthogoval_two {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ S₁.IsKOrthogoval 2 S₂ := Iff.rfl

lemma isOrthogoval_iff_of_finite [Finite X] {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ ∀ l₁ ∈ S₁.lines, ∀ l₂ ∈ S₂.lines, (l₁ ∩ l₂).ncard ≤ 2 :=
  isKOrthogoval_iff_of_finite

theorem IsOrthogoval.symm {S₁ S₂ : ProjectiveSpaceOn K d X} (h : S₁.IsOrthogoval S₂) :
    S₂.IsOrthogoval S₁ := IsKOrthogoval.symm h

theorem isOrthogoval_comm {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ S₂.IsOrthogoval S₁ := isKOrthogoval_comm

@[simp] theorem isOrthogoval_map_iff (f : X ≃ Y) {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (S₁.map f).IsOrthogoval (S₂.map f) ↔ S₁.IsOrthogoval S₂ := isKOrthogoval_map_iff f

@[simp] theorem isOrthogoval_smul_iff (f : Equiv.Perm X) {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (f • S₁).IsOrthogoval (f • S₂) ↔ S₁.IsOrthogoval S₂ := isKOrthogoval_smul_iff f

/-- Segre cap characterization of projective orthogovality: `S₁` and `S₂` are orthogoval iff every
line of `S₁` is a cap of `S₂`. -/
theorem isOrthogoval_iff_forall_lines_isCap {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsOrthogoval S₂ ↔ ∀ l ∈ S₁.lines, S₂.IsCap l := Iff.rfl

/-- A set `calS` of projective spaces on `X` is *mutually $k$-orthogoval* if distinct members are
$k$-orthogoval. -/
def IsMutuallyKOrthogoval (k : ℕ) (calS : Set (ProjectiveSpaceOn K d X)) : Prop :=
  calS.Pairwise (IsKOrthogoval k)

lemma isMutuallyKOrthogoval_def (k : ℕ) (calS : Set (ProjectiveSpaceOn K d X)) :
    IsMutuallyKOrthogoval k calS = calS.Pairwise (IsKOrthogoval k) := rfl

@[simp, grind =] lemma isMutuallyKOrthogoval_iff {k : ℕ} {calS : Set (ProjectiveSpaceOn K d X)} :
    IsMutuallyKOrthogoval k calS ↔ calS.Pairwise (IsKOrthogoval k) := Iff.rfl

/-- A set `calS` of projective spaces on `X` is *mutually orthogoval* if distinct members are
orthogoval. -/
def IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X)) : Prop := calS.Pairwise IsOrthogoval

lemma isMutuallyOrthogoval_def (calS : Set (ProjectiveSpaceOn K d X)) :
    IsMutuallyOrthogoval calS = calS.Pairwise IsOrthogoval := rfl

@[simp, grind =] lemma isMutuallyOrthogoval_iff {calS : Set (ProjectiveSpaceOn K d X)} :
    IsMutuallyOrthogoval calS ↔ calS.Pairwise IsOrthogoval := Iff.rfl

/-- Constructs a `Finset` of `m` mutually $k$-orthogoval projective spaces from a pairwise
$k$-orthogoval, pointwise irreflexive family `F : Fin m → ProjectiveSpaceOn K d X`. -/
theorem exists_finset_isMutuallyKOrthogoval_of_pairwise {k m : ℕ}
    (F : Fin m → ProjectiveSpaceOn K d X)
    (hpair : Pairwise (fun i j ↦ (F i).IsKOrthogoval k (F j)))
    (hirr : ∀ i, ¬ (F i).IsKOrthogoval k (F i)) :
    ∃ calS : Finset (ProjectiveSpaceOn K d X), calS.card = m ∧
      (calS : Set (ProjectiveSpaceOn K d X)) = Set.range F ∧
      IsMutuallyKOrthogoval k (calS : Set (ProjectiveSpaceOn K d X)) :=
  ⟨finsetOfPairwiseIrrefl F hpair hirr, spec_finsetOfPairwiseIrrefl F hpair hirr⟩

/-- Constructs a `Finset` of `m` mutually orthogoval projective spaces from a pairwise orthogoval,
pointwise irreflexive family `F : Fin m → ProjectiveSpaceOn K d X`. -/
theorem exists_finset_isMutuallyOrthogoval_of_pairwise {m : ℕ}
    (F : Fin m → ProjectiveSpaceOn K d X)
    (hpair : Pairwise (fun i j ↦ (F i).IsOrthogoval (F j)))
    (hirr : ∀ i, ¬ (F i).IsOrthogoval (F i)) :
    ∃ calS : Finset (ProjectiveSpaceOn K d X), calS.card = m ∧
      (calS : Set (ProjectiveSpaceOn K d X)) = Set.range F ∧
      IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X)) :=
  ⟨finsetOfPairwiseIrrefl F hpair hirr, spec_finsetOfPairwiseIrrefl F hpair hirr⟩

/-! ### Orthomorphisms on `ProjectiveSpaceOn` -/

/-- A permutation `f : Equiv.Perm X` is an *orthomorphism* of `S` if `f '' l` is a cap of `S`
for every `l ∈ S.lines`. -/
def IsOrthomorphism (S : ProjectiveSpaceOn K d X) (f : Equiv.Perm X) : Prop :=
  ∀ l ∈ S.lines, S.IsCap (f '' l)

lemma isOrthomorphism_def (S : ProjectiveSpaceOn K d X) (f : Equiv.Perm X) :
    S.IsOrthomorphism f = ∀ l ∈ S.lines, S.IsCap (f '' l) := rfl

@[grind =] lemma isOrthomorphism_iff {S : ProjectiveSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ ∀ l ∈ S.lines, S.IsCap (f '' l) := Iff.rfl

/-- Function-level orthomorphism predicate on bare maps `f : X → X`. -/
def IsOrthomorphismFun (S : ProjectiveSpaceOn K d X) (f : X → X) : Prop :=
  Function.Bijective f ∧ ∀ l ∈ S.lines, S.IsCap (f '' l)

lemma isOrthomorphismFun_def (S : ProjectiveSpaceOn K d X) (f : X → X) :
    S.IsOrthomorphismFun f = (Function.Bijective f ∧ ∀ l ∈ S.lines, S.IsCap (f '' l)) := rfl

@[grind =] lemma isOrthomorphismFun_iff {S : ProjectiveSpaceOn K d X} {f : X → X} :
    S.IsOrthomorphismFun f ↔ Function.Bijective f ∧ ∀ l ∈ S.lines, S.IsCap (f '' l) := Iff.rfl

@[simp] theorem isOrthomorphismFun_coe_iff {S : ProjectiveSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphismFun (f : X → X) ↔ S.IsOrthomorphism f := and_iff_right f.bijective

theorem IsOrthomorphismFun.isOrthomorphism_ofBijective {S : ProjectiveSpaceOn K d X} {f : X → X}
    (hf : S.IsOrthomorphismFun f) : S.IsOrthomorphism (Equiv.ofBijective f hf.1) :=
  fun l hl ↦ by simpa [isCap_iff] using hf.2 l hl

/-- `f` is an orthomorphism of `S` iff `f • S` is orthogoval to `S`. -/
theorem isOrthomorphism_iff_smul_isOrthogoval {S : ProjectiveSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ (f • S).IsOrthogoval S := by
  rw [isOrthomorphism_iff, isOrthogoval_iff_forall_lines_isCap, lines_smul]; simp

theorem isOrthomorphism_iff_isOrthogoval_smul {S : ProjectiveSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f ↔ S.IsOrthogoval (f • S) :=
  isOrthomorphism_iff_smul_isOrthogoval.trans isOrthogoval_comm

/-- `f • S` is orthogoval to `S` iff `(g * f) • S` is orthogoval to `g • S`. -/
theorem smul_isOrthogoval_iff_mul_smul_isOrthogoval {S : ProjectiveSpaceOn K d X}
    (f g : Equiv.Perm X) : (f • S).IsOrthogoval S ↔ ((g * f) • S).IsOrthogoval (g • S) := by
  rw [mul_smul, isOrthogoval_smul_iff]

/-- `f⁻¹` is an orthomorphism of `S` iff `f` is. -/
@[simp] theorem isOrthomorphism_inv_iff {S : ProjectiveSpaceOn K d X} {f : Equiv.Perm X} :
    S.IsOrthomorphism f⁻¹ ↔ S.IsOrthomorphism f := by
  rw [isOrthomorphism_iff_smul_isOrthogoval, isOrthomorphism_iff_smul_isOrthogoval,
    smul_isOrthogoval_iff_mul_smul_isOrthogoval f⁻¹ f, mul_inv_cancel, one_smul,
    isOrthogoval_comm]

/-- If `f ^ i` is an orthomorphism of `S` for `1 ≤ i ≤ n`, then `(f ^ i) • S` and `(f ^ j) • S`
are orthogoval whenever `i < j ≤ n`. -/
theorem pairwise_isOrthogoval_pow_smul {S : ProjectiveSpaceOn K d X} {f : Equiv.Perm X} {n : ℕ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → S.IsOrthomorphism (f ^ i))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) : ((f ^ i) • S).IsOrthogoval ((f ^ j) • S) :=
  pairwise_rel_pow_smul IsOrthogoval IsOrthogoval.symm (fun g ↦ isOrthogoval_smul_iff g)
    (fun i hi1 hin ↦ isOrthomorphism_iff_smul_isOrthogoval.mp (h i hi1 hin)) hij hjn

/-- When `¬ S.IsOrthogoval S` and `f ^ i` is an orthomorphism for `1 ≤ i ≤ n`, the spaces
`{(f ^ i) • S | i ≤ n}` form a `Finset` of cardinality `n + 1` that is mutually orthogoval. -/
theorem exists_finset_isMutuallyOrthogoval_pow_smul {S : ProjectiveSpaceOn K d X}
    {f : Equiv.Perm X} {n : ℕ} (hirr : ¬ S.IsOrthogoval S)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → S.IsOrthomorphism (f ^ i)) :
    ∃ calS : Finset (ProjectiveSpaceOn K d X), calS.card = n + 1 ∧
      (calS : Set (ProjectiveSpaceOn K d X)) = { T | ∃ i ≤ n, (f ^ i) • S = T } ∧
      IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X)) :=
  exists_finset_pow_smul IsOrthogoval IsOrthogoval.symm (fun g ↦ isOrthogoval_smul_iff g) hirr
    (fun i hi1 hin ↦ isOrthomorphism_iff_smul_isOrthogoval.mp (h i hi1 hin))

end Orthogovality

section Irreflexivity

variable {K : Type*} [Field K] [Finite K] {d : ℕ} {X : Type*}

/-- Over `[Field K] [Finite K]` with `1 ≤ d` and `k ≤ Nat.card K`, no projective space
`S : ProjectiveSpaceOn K d X` is $k$-orthogoval to itself. -/
theorem not_isKOrthogoval_self (S : ProjectiveSpaceOn K d X) (hd : 1 ≤ d)
    {k : ℕ} (hk : k ≤ Nat.card K) : ¬ S.IsKOrthogoval k S := by
  intro h; obtain ⟨l, hl⟩ := S.lines_nonempty_of_one_le hd
  have hle := (h l hl l hl).2; rw [Set.inter_self, ncard_of_mem_lines hl] at hle; omega

/-- Over **every** finite field `K` and for every `1 ≤ d`, no projective space
`S : ProjectiveSpaceOn K d X` is orthogoval to itself. -/
theorem not_isOrthogoval_self (S : ProjectiveSpaceOn K d X) (hd : 1 ≤ d) :
    ¬ S.IsOrthogoval S :=
  S.not_isKOrthogoval_self hd (Nat.lt_iff_add_one_le.mp (Finite.one_lt_card (α := K)))

/-- Over **every** finite field `K` and `1 ≤ d`, if `f ^ i` is an orthomorphism of `S` for
`1 ≤ i ≤ n`, then `{(f ^ i) • S | i ≤ n}` is a `Finset` of cardinality `n + 1` of mutually
orthogoval projective spaces. -/
theorem exists_finset_isMutuallyOrthogoval_pow_smul_of_one_le (S : ProjectiveSpaceOn K d X)
    {f : Equiv.Perm X} {n : ℕ} (hd : 1 ≤ d)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → S.IsOrthomorphism (f ^ i)) :
    ∃ calS : Finset (ProjectiveSpaceOn K d X), calS.card = n + 1 ∧
      (calS : Set (ProjectiveSpaceOn K d X)) = { T | ∃ i ≤ n, (f ^ i) • S = T } ∧
      IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X)) :=
  exists_finset_isMutuallyOrthogoval_pow_smul (S.not_isOrthogoval_self hd) h

end Irreflexivity

end ProjectiveSpaceOn

end Papers.arxiv_2403_12860
