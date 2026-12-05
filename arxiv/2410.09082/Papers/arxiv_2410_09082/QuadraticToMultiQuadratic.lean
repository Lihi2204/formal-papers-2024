module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Quadratic
public import Papers.arxiv_2410_09082.MultiQuadratic

/-!
# Bridge from 2-Variable Quadratic Maps to $m$-Dimensional Quadratic Maps

Auxiliary algebraic bridge used in the restricted-domain (`E \ {0}`) proofs of Corollaries 3 and 4
of Baza, Rossafi, and Mouniane (`arXiv:2410.09082`): any function `f : X → Y` satisfying the
classical 2-variable quadratic functional equation `IsQuadraticOn E f` on a symmetric linear-closed
set `E` automatically satisfies the $m$-dimensional quadratic functional equation
`IsMultiQuadraticOn m E f` for every `m : ℕ`.

## Main declarations

* `Papers.arxiv_2410_09082.isMultiQuadraticOn_of_isQuadraticOn`: `IsQuadraticOn E f` implies
  `IsMultiQuadraticOn m E f` for all `m : ℕ`.
-/

@[expose] public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

section QuadraticToMultiQuadratic

private lemma isQuadraticOn_map_zero {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E)
    {f : X → Y} (hq : IsQuadraticOn E f) : f 0 = 0 := by
  have h0 := hq 0 hE.zero_mem 0 hE.zero_mem
  rw [add_zero, sub_self, ← two_nsmul] at h0
  have hzero : (2 : ℕ) • f 0 = 0 := by
    have hsub := congr_arg (fun z : Y ↦ z - (2 : ℕ) • f 0) h0
    simpa using hsub.symm
  have htwo : ((2 : ℝ) : 𝕜') • f 0 = 0 := by
    rw [RCLike.ofReal_ofNat, two_smul, ← two_nsmul]
    exact hzero
  have hhalf := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) htwo
  have hc : ((1 / 2 : ℝ) : 𝕜') * ((2 : ℝ) : 𝕜') = 1 := by norm_num
  rw [smul_smul, hc, one_smul, smul_zero] at hhalf
  exact hhalf

private lemma isQuadraticOn_neg {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E)
    {f : X → Y} (hq : IsQuadraticOn E f) {x : X} (hx : x ∈ E) : f (-x) = f x := by
  have hf0 : f 0 = 0 := isQuadraticOn_map_zero (𝕜' := 𝕜') hE hq
  have h0 := hq 0 hE.zero_mem x hx
  rw [zero_add, zero_sub, hf0, nsmul_zero, zero_add, two_nsmul] at h0
  exact add_left_cancel h0

private lemma isQuadraticOn_three_sum {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E)
    {f : X → Y} (hq : IsQuadraticOn E f) {a b c : X} (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) :
    f (a + b + c) + f a + f b + f c = f (a + b) + f (a + c) + f (b + c) := by
  have q1 := hq (a + b) (hE.add_mem ha hb) c hc
  have q2 := hq (a + c) (hE.add_mem ha hc) b hb
  have q4 := hq a ha (b - c) (hE.sub_mem hb hc)
  have qbc := hq b hb c hc
  have e2 : a + c + b = a + b + c := add_right_comm a c b
  have e4a : a + (b - c) = a + b - c := (add_sub_assoc a b c).symm
  have e4b : a - (b - c) = a + c - b := by abel
  rw [e2] at q2
  rw [e4a, e4b] at q4
  have h12 : (f (a + b + c) + f (a + b - c)) + (f (a + b + c) + f (a + c - b)) -
      (f (a + b - c) + f (a + c - b)) =
      (2 : ℕ) • f (a + b) + (2 : ℕ) • f c + ((2 : ℕ) • f (a + c) + (2 : ℕ) • f b) -
        ((2 : ℕ) • f a + (2 : ℕ) • f (b - c)) := by
    rw [q1, q2, q4]
  have hbc_step : (f (b + c) + f (b - c)) + (f (b + c) + f (b - c)) =
      (2 : ℕ) • f b + (2 : ℕ) • f c + ((2 : ℕ) • f b + (2 : ℕ) • f c) := by
    rw [qbc]
  have htwo : ((2 : ℝ) : 𝕜') • (f (a + b + c) + f a + f b + f c) =
      ((2 : ℝ) : 𝕜') • (f (a + b) + f (a + c) + f (b + c)) := by
    rw [RCLike.ofReal_ofNat, two_smul, two_smul]
    calc
      f (a + b + c) + f a + f b + f c + (f (a + b + c) + f a + f b + f c)
        = ((f (a + b + c) + f (a + b - c)) + (f (a + b + c) + f (a + c - b)) -
              (f (a + b - c) + f (a + c - b))) +
            ((2 : ℕ) • f b + (2 : ℕ) • f c + ((2 : ℕ) • f b + (2 : ℕ) • f c)) +
            (f a + f a - f b - f b - f c - f c) := by
          simp only [two_nsmul]
          abel
      _ = (((2 : ℕ) • f (a + b) + (2 : ℕ) • f c + ((2 : ℕ) • f (a + c) + (2 : ℕ) • f b) -
              ((2 : ℕ) • f a + (2 : ℕ) • f (b - c))) +
            ((f (b + c) + f (b - c)) + (f (b + c) + f (b - c)))) +
            (f a + f a - f b - f b - f c - f c) := by
          rw [h12, ← hbc_step]
      _ = f (a + b) + f (a + c) + f (b + c) + (f (a + b) + f (a + c) + f (b + c)) := by
          simp only [two_nsmul]
          abel
  have hhalf := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) htwo
  have hc_half : ((1 / 2 : ℝ) : 𝕜') * ((2 : ℝ) : 𝕜') = 1 := by norm_num
  rw [smul_smul, smul_smul, hc_half, one_smul, one_smul] at hhalf
  exact hhalf

private lemma isQuadraticOn_add_finset_sum {𝕜 𝕜' X Y ι : Type*} [Field 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {f : X → Y} (hq : IsQuadraticOn E f)
    {x : X} (hx : x ∈ E) (s : Finset ι) (g : ι → X) (hg : ∀ i ∈ s, g i ∈ E) :
    f (x + ∑ i ∈ s, g i) - f x - f (∑ i ∈ s, g i) =
      ∑ i ∈ s, (f (x + g i) - f x - f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [isQuadraticOn_map_zero (𝕜' := 𝕜') hE hq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem : g a ∈ E := hg a (Finset.mem_insert_self a s)
    have hs_mem : ∀ i ∈ s, g i ∈ E := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_mem : ∑ i ∈ s, g i ∈ E :=
      Finset.sum_induction g (fun z ↦ z ∈ E) (fun u v hu hv ↦ hE.add_mem hu hv) hE.zero_mem hs_mem
    have h3 := isQuadraticOn_three_sum (𝕜' := 𝕜') hE hq hx ha_mem hsum_mem
    have hih := ih hs_mem
    have hassoc : x + (g a + ∑ i ∈ s, g i) = x + g a + ∑ i ∈ s, g i := (add_assoc _ _ _).symm
    rw [hassoc]
    calc
      f (x + g a + ∑ i ∈ s, g i) - f x - f (g a + ∑ i ∈ s, g i)
        = (f (x + g a + ∑ i ∈ s, g i) + f x + f (g a) + f (∑ i ∈ s, g i)) -
            f (g a + ∑ i ∈ s, g i) - f (x + ∑ i ∈ s, g i) +
            (f (x + ∑ i ∈ s, g i) - f x - f (∑ i ∈ s, g i)) - f x - f (g a) := by abel
      _ = (f (x + g a) + f (x + ∑ i ∈ s, g i) + f (g a + ∑ i ∈ s, g i)) -
            f (g a + ∑ i ∈ s, g i) - f (x + ∑ i ∈ s, g i) +
            (∑ i ∈ s, (f (x + g i) - f x - f (g i))) - f x - f (g a) := by rw [h3, hih]
      _ = (f (x + g a) - f x - f (g a)) + ∑ i ∈ s, (f (x + g i) - f x - f (g i)) := by abel

private lemma isQuadraticOn_finset_sum {𝕜 𝕜' X Y ι : Type*} [Field 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {f : X → Y} (hq : IsQuadraticOn E f)
    (s : Finset ι) (g : ι → X) (hg : ∀ i ∈ s, g i ∈ E) :
    ((2 : ℝ) : 𝕜') • f (∑ i ∈ s, g i) =
      ((2 : ℝ) : 𝕜') • (∑ i ∈ s, f (g i)) +
        ∑ p ∈ s.offDiag, (f (g p.1 + g p.2) - f (g p.1) - f (g p.2)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [isQuadraticOn_map_zero (𝕜' := 𝕜') hE hq]
  | @insert a s ha ih =>
    have ha_mem : g a ∈ E := hg a (Finset.mem_insert_self a s)
    have hs_mem : ∀ i ∈ s, g i ∈ E := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hstep := isQuadraticOn_add_finset_sum (𝕜' := 𝕜') hE hq ha_mem s g hs_mem
    have hih := ih hs_mem
    have hoff_split : (insert a s).offDiag =
        s.offDiag ∪ (s.image (fun x ↦ (a, x)) ∪ s.image (fun x ↦ (x, a))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨rfl | hu, rfl | hv, huv⟩
        · exact absurd rfl huv
        · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
        · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
        · exact Or.inl ⟨hu, hv, huv⟩
      · rintro (⟨hu, hv, huv⟩ | ⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact ⟨Or.inr hu, Or.inr hv, huv⟩
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨Or.inl rfl, Or.inr hx, fun h' ↦ ha (h' ▸ hx)⟩
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨Or.inr hx, Or.inl rfl, fun h' ↦ ha (h' ▸ hx)⟩
    have hdisj1 : Disjoint s.offDiag (s.image (fun x ↦ (a, x)) ∪ s.image (fun x ↦ (x, a))) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_image] at h1 h2
      rcases h2 with ⟨x, _, h⟩ | ⟨x, _, h⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ha h1.1
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ha h1.2.1
    have hdisj2 : Disjoint (s.image (fun x ↦ (a, x))) (s.image (fun x ↦ (x, a))) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨x, hx, h1⟩
      rcases h2 with ⟨y, _, h2⟩
      have hxa : x = a := (Prod.mk.inj (h1.trans h2.symm)).2
      exact ha (hxa ▸ hx)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hoff_split, Finset.sum_union hdisj1,
      Finset.sum_union hdisj2,
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hcomm : ∑ x ∈ s, (f (g x + g a) - f (g x) - f (g a)) =
        ∑ x ∈ s, (f (g a + g x) - f (g a) - f (g x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [add_comm (g x) (g a)]
      abel
    rw [hcomm, ← hstep]
    rw [RCLike.ofReal_ofNat, two_smul, two_smul] at hih ⊢
    calc
      f (g a + ∑ i ∈ s, g i) + f (g a + ∑ i ∈ s, g i)
        = (f (g a + ∑ i ∈ s, g i) - f (g a) - f (∑ i ∈ s, g i)) +
            (f (g a + ∑ i ∈ s, g i) - f (g a) - f (∑ i ∈ s, g i)) +
            (f (g a) + f (g a)) + (f (∑ i ∈ s, g i) + f (∑ i ∈ s, g i)) := by abel
      _ = (f (g a + ∑ i ∈ s, g i) - f (g a) - f (∑ i ∈ s, g i)) +
            (f (g a + ∑ i ∈ s, g i) - f (g a) - f (∑ i ∈ s, g i)) +
            (f (g a) + f (g a)) +
            (∑ i ∈ s, f (g i) + ∑ i ∈ s, f (g i) +
              ∑ p ∈ s.offDiag, (f (g p.1 + g p.2) - f (g p.1) - f (g p.2))) := by rw [hih]
      _ = f (g a) + ∑ i ∈ s, f (g i) + (f (g a) + ∑ i ∈ s, f (g i)) +
            (∑ p ∈ s.offDiag, (f (g p.1 + g p.2) - f (g p.1) - f (g p.2)) +
              ((f (g a + ∑ i ∈ s, g i) - f (g a) - f (∑ i ∈ s, g i)) +
                (f (g a + ∑ i ∈ s, g i) - f (g a) - f (∑ i ∈ s, g i)))) := by abel

private lemma offDiag_strictPairs_sum {m : ℕ} {Y : Type*} [AddCommGroup Y]
    (h : Fin m → Fin m → Y) (hsym : ∀ i j, h i j = h j i) :
    ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, h p.1 p.2 =
      (2 : ℕ) • ∑ p ∈ strictPairs m, h p.1 p.2 := by
  classical
  have hsplit : (Finset.univ : Finset (Fin m)).offDiag =
      strictPairs m ∪ (strictPairs m).image (fun p ↦ (p.2, p.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, mem_strictPairs,
      Finset.mem_image]
    constructor
    · intro hne
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact absurd rfl hne
      · exact Or.inr ⟨(j, i), hgt, rfl⟩
    · rintro (hlt | ⟨⟨a, b⟩, hlt, hab⟩)
      · exact hlt.ne
      · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        exact hlt.ne'
  have hdisj : Disjoint (strictPairs m) ((strictPairs m).image (fun p ↦ (p.2, p.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [mem_strictPairs, Finset.mem_image] at h1 h2
    rcases h2 with ⟨⟨a, b⟩, hlt, hab⟩
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    exact lt_asymm h1 hlt
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ Prod.ext (Prod.mk.inj hab).2 (Prod.mk.inj hab).1)]
  have hswap : ∑ p ∈ strictPairs m, h p.2 p.1 = ∑ p ∈ strictPairs m, h p.1 p.2 :=
    Finset.sum_congr rfl fun p _ ↦ hsym p.2 p.1
  rw [hswap, two_nsmul]

private lemma sum_strictPairs_add {𝕜' Y : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {m : ℕ} (g : Fin m → Y) :
    ∑ p ∈ strictPairs m, (g p.1 + g p.2) = (m - 1) • ∑ i : Fin m, g i := by
  classical
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (g p.1 + g p.2) =
      (2 * (m - 1)) • ∑ i : Fin m, g i := by
    have h1 : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (g p.1 + g p.2) =
        (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p.1) +
        (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p.2) := Finset.sum_add_distrib
    have hp1 : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p.1 =
        (m - 1) • ∑ i : Fin m, g i := by
      have hbi_set : (Finset.univ : Finset (Fin m)).offDiag =
          (Finset.univ : Finset (Fin m)).biUnion
            (fun i ↦ ((Finset.univ : Finset (Fin m)).erase i).image (fun j ↦ (i, j))) := by
        ext ⟨a, b⟩
        simp [Finset.mem_offDiag, eq_comm]
      rw [hbi_set, Finset.sum_biUnion]
      · rw [← Finset.sum_nsmul]
        refine Finset.sum_congr rfl fun (i : Fin m) _ ↦
          (?_ : ∑ p ∈ ((Finset.univ : Finset (Fin m)).erase i).image (fun j ↦ (i, j)), g p.1 =
            (m - 1) • g i)
        have himg : ∑ p ∈ ((Finset.univ : Finset (Fin m)).erase i).image (fun j ↦ (i, j)), g p.1 =
            ∑ _j ∈ (Finset.univ : Finset (Fin m)).erase i, g i :=
          Finset.sum_image (f := fun p : Fin m × Fin m ↦ g p.1)
            (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        rw [himg]
        simp [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro i _ j _ hij
        simp only [Function.onFun, Finset.disjoint_left]
        intro ⟨a, b⟩ ha hb
        simp only [Finset.mem_image] at ha hb
        rcases ha with ⟨_, _, h1⟩
        rcases hb with ⟨_, _, h2⟩
        exact hij ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
    have hp2 : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p.2 =
        (m - 1) • ∑ i : Fin m, g i := by
      have hswap : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p.2 =
          ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p.1 := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
          exact hp.symm
        · intro p₁ _ p₂ _ h
          exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨(p.2, p.1), hp.symm, rfl⟩
        · intro _ _
          rfl
      rw [hswap, hp1]
    rw [h1, hp1, hp2, ← two_nsmul, ← mul_nsmul']
  have hoff2 := offDiag_strictPairs_sum (fun i j : Fin m ↦ g i + g j) (fun i j ↦ add_comm _ _)
  rw [hoff2, mul_nsmul'] at hoff
  have htwo : ((2 : ℝ) : 𝕜') • ∑ p ∈ strictPairs m, (g p.1 + g p.2) =
      ((2 : ℝ) : 𝕜') • ((m - 1) • ∑ i : Fin m, g i) := by
    rw [RCLike.ofReal_ofNat, two_smul, two_smul, ← two_nsmul, ← two_nsmul]
    exact hoff
  have hhalf := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) htwo
  have hc_half : ((1 / 2 : ℝ) : 𝕜') * ((2 : ℝ) : 𝕜') = 1 := by norm_num
  rw [smul_smul, smul_smul, hc_half, one_smul, one_smul] at hhalf
  exact hhalf

/-- Any 2-variable quadratic map `IsQuadraticOn E f` on a symmetric linear-closed set `E`
satisfies the $m$-dimensional quadratic functional equation `IsMultiQuadraticOn m E f` for every
`m : ℕ`. -/
theorem isMultiQuadraticOn_of_isQuadraticOn {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {f : X → Y} (hq : IsQuadraticOn E f) (m : ℕ) :
    IsMultiQuadraticOn m E f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · intro x _
    have hemp : strictPairs 0 = ∅ := by
      ext ⟨i, _⟩
      exact Fin.elim0 i
    simp [hemp, isQuadraticOn_map_zero (𝕜' := 𝕜') hE hq]
  · intro x hx
    have hsum_off := isQuadraticOn_finset_sum (𝕜' := 𝕜') hE hq Finset.univ x (fun i _ ↦ hx i)
    have hsym_off := offDiag_strictPairs_sum
      (fun i j : Fin m ↦ f (x i + x j) - f (x i) - f (x j))
      (fun i j ↦ by rw [add_comm (x i) (x j)]; abel)
    rw [hsym_off] at hsum_off
    have htwo_pair : (2 : ℕ) • ∑ p ∈ strictPairs m, (f (x p.1 + x p.2) - f (x p.1) - f (x p.2)) =
        ((2 : ℝ) : 𝕜') • ∑ p ∈ strictPairs m, (f (x p.1 + x p.2) - f (x p.1) - f (x p.2)) := by
      rw [RCLike.ofReal_ofNat, ← Nat.cast_smul_eq_nsmul 𝕜' 2, Nat.cast_ofNat]
    rw [htwo_pair, ← smul_add] at hsum_off
    have hhalf := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) hsum_off
    have hc_half : ((1 / 2 : ℝ) : 𝕜') * ((2 : ℝ) : 𝕜') = 1 := by norm_num
    rw [smul_smul, smul_smul, hc_half, one_smul, one_smul] at hhalf
    rw [hhalf, add_assoc, ← Finset.sum_add_distrib]
    have hpair_comb : ∀ p ∈ strictPairs m,
        f (x p.1 + x p.2) - f (x p.1) - f (x p.2) + f (x p.1 - x p.2) =
          f (x p.1) + f (x p.2) := by
      intro p _
      have hpq := hq (x p.1) (hx p.1) (x p.2) (hx p.2)
      rw [two_nsmul, two_nsmul] at hpq
      calc
        f (x p.1 + x p.2) - f (x p.1) - f (x p.2) + f (x p.1 - x p.2)
          = (f (x p.1 + x p.2) + f (x p.1 - x p.2)) - f (x p.1) - f (x p.2) := by abel
        _ = (f (x p.1) + f (x p.1) + (f (x p.2) + f (x p.2))) - f (x p.1) - f (x p.2) := by
            rw [hpq]
        _ = f (x p.1) + f (x p.2) := by abel
    rw [Finset.sum_congr rfl hpair_comb,
      sum_strictPairs_add (𝕜' := 𝕜') (Y := Y) (fun i : Fin m ↦ f (x i))]
    nth_rw 1 [← one_nsmul (M := Y) (∑ i : Fin m, f (x i))]
    rw [← add_nsmul]
    congr 1
    omega

end QuadraticToMultiQuadratic

end Papers.arxiv_2410_09082
