module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs

/-!
# Triangle Characterization for 3-Neighbor Bootstrap Percolation on `Q_{n,k}`

This module proves the exact combinatorial characterization of $3$-neighbor bootstrap percolation
on the generalized Hamming cube $Q_{n,k}$ for $k = 2$ and all $k \ge 3$: an initial set
$\mathcal{A}_0$ percolates if and only if it contains three distinct vertices whose pairwise
Hamming distances are at most $2k$.

## Main declarations

* `Papers.arxiv_2412_20982.isNeighborPercolating_three_k_two_iff`: characterization of
  $3$-neighbor percolation on $Q_{n,2}$.
* `Papers.arxiv_2412_20982.isNeighborPercolating_three_iff`: characterization of $3$-neighbor
  percolation on $Q_{n,k}$ for all $k \ge 3$.

## Source correspondence

Corresponds to `\label{lemma:triangle}` (Section 4.1, `main.tex`,
L602–698) and `\label{lemmaV2}` (Section 4.2, L767–1022) of `arXiv:2412.20982v4` ("Bootstrap
percolation on a generalized Hamming cube", Fengxing Zhu).

## Formalization notes

None (minor typos in the proof constructions of `\label{lemma:triangle}` Case 9 and
`\label{lemmaV2}` Cases 2.1, 2.2, 2.4, 3.1.3, 3.2.1–3.2.7 are repaired internally in the proofs
while the stated lemma conclusions hold verbatim).
-/

public section

namespace Papers.arxiv_2412_20982

open Finset SimpleGraph

/-! ### Bitmask vectors, Hamming distance helpers, and 2-subcube percolation -/

private def maskVec (n : ℕ) (S : Finset ℕ) : Fin n → Bool :=
  fun i ↦ decide (i.1 ∈ S)

@[simp]
private theorem maskVec_apply (n : ℕ) (S : Finset ℕ) (i : Fin n) :
    maskVec n S i = decide (i.1 ∈ S) := rfl

private theorem maskVec_empty (n : ℕ) : maskVec n ∅ = zeroVec n := by
  ext i
  simp

private theorem maskVec_Ico (n l u : ℕ) : maskVec n (Finset.Ico l u) = intervalVec n l u := by
  ext i
  simp [Finset.mem_Ico]

private theorem hammingDist_maskVec {n : ℕ} {S T : Finset ℕ}
    (hS : ∀ x ∈ S, x < n) (hT : ∀ x ∈ T, x < n) :
    hammingDist (maskVec n S) (maskVec n T) = S.card + T.card - 2 * (S ∩ T).card := by
  classical
  have himg : (Finset.univ.filter fun i : Fin n ↦ maskVec n S i ≠ maskVec n T i).image Fin.val =
      (S \ T) ∪ (T \ S) := by
    ext m
    simp only [Finset.mem_image, ne_eq, maskVec_apply,
      Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨i, hi⟩, hne, rfl⟩
      by_cases hmS : i ∈ S <;> by_cases hmT : i ∈ T <;> simp [hmS, hmT] at hne ⊢
    · rintro (⟨hmS, hmT⟩ | ⟨hmT, hmS⟩)
      · exact ⟨⟨m, hS m hmS⟩, by simp [hmS, hmT], rfl⟩
      · exact ⟨⟨m, hT m hmT⟩, by simp [hmS, hmT], rfl⟩
  have hcard : hammingDist (maskVec n S) (maskVec n T) = ((S \ T) ∪ (T \ S)).card := by
    rw [hammingDist, ← himg, Finset.card_image_of_injective _ Fin.val_injective]
  rw [hcard, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have h2 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h2
  omega

private theorem intervalVec_zero_zero (n : ℕ) : intervalVec n 0 0 = zeroVec n := by
  ext i
  simp

private theorem insert_Ico_eq_left {j l u : ℕ} (hjl : j + 1 = l) (hlu : l ≤ u) :
    insert j (Finset.Ico l u) = Finset.Ico j u := by
  subst hjl
  ext x
  simp only [Finset.mem_insert, Finset.mem_Ico]
  omega

private theorem insert_Ico_eq_right {j l u : ℕ} (hju : j = u) (hlu : l ≤ u) :
    insert j (Finset.Ico l u) = Finset.Ico l (u + 1) := by
  subst hju
  ext x
  simp only [Finset.mem_insert, Finset.mem_Ico]
  omega

private theorem insert_Ico_eq_both {j₁ j₂ l u : ℕ} (h1 : j₁ + 1 = l) (h2 : j₂ = u)
    (hlu : l ≤ u) :
    insert j₁ (insert j₂ (Finset.Ico l u)) = Finset.Ico j₁ (u + 1) := by
  rw [insert_Ico_eq_right h2 hlu, insert_Ico_eq_left h1 (by omega)]

private theorem hammingDist_maskVec_Ico {n a b c d : ℕ} (hb : b ≤ n) (hd : d ≤ n) :
    hammingDist (maskVec n (Finset.Ico a b)) (maskVec n (Finset.Ico c d)) =
      (b - a) + (d - c) - 2 * (min b d - max a c) := by
  have hsub1 : ∀ x ∈ Finset.Ico a b, x < n := fun x hx ↦
    (Finset.mem_Ico.mp hx).2.trans_le hb
  have hsub2 : ∀ x ∈ Finset.Ico c d, x < n := fun x hx ↦
    (Finset.mem_Ico.mp hx).2.trans_le hd
  rw [hammingDist_maskVec hsub1 hsub2, Finset.Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico,
    Nat.card_Ico]

private theorem hammingDist_maskVec_insert_Ico {n j a b c d : ℕ} (hj : j < n)
    (hjab : j ∉ Finset.Ico a b) (hb : b ≤ n) (hd : d ≤ n) :
    hammingDist (maskVec n (insert j (Finset.Ico a b))) (maskVec n (Finset.Ico c d)) =
      (b - a + 1) + (d - c) -
        2 * ((min b d - max a c) + if c ≤ j ∧ j < d then 1 else 0) := by
  have hsub1 : ∀ x ∈ insert j (Finset.Ico a b), x < n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hj
    · exact (Finset.mem_Ico.mp hx).2.trans_le hb
  have hsub2 : ∀ x ∈ Finset.Ico c d, x < n := fun x hx ↦
    (Finset.mem_Ico.mp hx).2.trans_le hd
  rw [hammingDist_maskVec hsub1 hsub2, Finset.card_insert_of_notMem hjab, Nat.card_Ico,
    Nat.card_Ico]
  by_cases hjcd : c ≤ j ∧ j < d
  · have hmem : j ∈ Finset.Ico c d := Finset.mem_Ico.mpr hjcd
    have hnot : j ∉ Finset.Ico a b ∩ Finset.Ico c d := fun h ↦
      hjab (Finset.mem_inter.mp h).1
    rw [Finset.insert_inter_of_mem hmem, Finset.card_insert_of_notMem hnot,
      Finset.Ico_inter_Ico, Nat.card_Ico]
    simp [hjcd]
  · have hnot : j ∉ Finset.Ico c d := by simpa [Finset.mem_Ico] using hjcd
    rw [Finset.insert_inter_of_notMem hnot, Finset.Ico_inter_Ico, Nat.card_Ico]
    simp [hjcd]

private theorem hammingDist_maskVec_Ico_insert {n a b j c d : ℕ} (hj : j < n)
    (hjcd : j ∉ Finset.Ico c d) (hb : b ≤ n) (hd : d ≤ n) :
    hammingDist (maskVec n (Finset.Ico a b)) (maskVec n (insert j (Finset.Ico c d))) =
      (d - c + 1) + (b - a) -
        2 * ((min d b - max c a) + if a ≤ j ∧ j < b then 1 else 0) := by
  rw [hammingDist_comm]
  exact hammingDist_maskVec_insert_Ico hj hjcd hd hb

private theorem hammingDist_maskVec_insert_both {n j : ℕ} {S T : Finset ℕ}
    (hj : j < n) (hjS : j ∉ S) (hjT : j ∉ T)
    (hS : ∀ x ∈ S, x < n) (hT : ∀ x ∈ T, x < n) :
    hammingDist (maskVec n (insert j S)) (maskVec n (insert j T)) =
      hammingDist (maskVec n S) (maskVec n T) := by
  have hS' : ∀ x ∈ insert j S, x < n := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hj
    · exact hS x hx
  have hT' : ∀ x ∈ insert j T, x < n := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hj
    · exact hT x hx
  have hinter : insert j S ∩ insert j T = insert j (S ∩ T) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    tauto
  rw [hammingDist_maskVec hS' hT', hammingDist_maskVec hS hT,
    Finset.card_insert_of_notMem hjS, Finset.card_insert_of_notMem hjT,
    hinter, Finset.card_insert_of_notMem fun h ↦ hjS (Finset.mem_inter.mp h).1]
  omega

private theorem percolate_of_twoSubcube_maskVec {n k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Fin n → Bool)} {S : Finset ℕ} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < n) (hj₂ : j₂ < n) (hne : j₁ ≠ j₂)
    (hj₁S : j₁ ∉ S) (hj₂S : j₂ ∉ S)
    (h00 : maskVec n S ∈ A) (h10 : maskVec n (insert j₁ S) ∈ A)
    (h01 : maskVec n (insert j₂ S) ∈ A)
    (h11 : maskVec n (insert j₁ (insert j₂ S)) ∈ A) :
    (qnkGraph n k).IsNeighborPercolating 3 A := by
  classical
  let f₁ : Fin n := ⟨j₁, hj₁⟩
  let f₂ : Fin n := ⟨j₂, hj₂⟩
  have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg Fin.val h)
  let c : Subcube (Fin n) := Subcube.ofVertexFinset (maskVec n S) {f₁, f₂}
  have hdim : 2 ≤ c.dim := by
    rw [Subcube.dim_ofVertexFinset, Finset.card_pair hfne]
  refine percolate_of_subcube (by omega : 2 ≤ 3) hk c hdim fun v hv ↦ ?_
  rw [Subcube.mem_verts_ofVertexFinset_iff] at hv
  have hv_eq : ∀ {b₁ b₂ : Bool} (hb₁ : v f₁ = b₁) (hb₂ : v f₂ = b₂) {T : Finset ℕ},
      (∀ i : Fin n, i ≠ f₁ → i ≠ f₂ → (i.1 ∈ T ↔ i.1 ∈ S)) →
      (j₁ ∈ T ↔ b₁ = true) → (j₂ ∈ T ↔ b₂ = true) → v = maskVec n T := by
    intro b₁ b₂ hb₁ hb₂ T hother hT1 hT2
    ext i
    by_cases hi1 : i = f₁
    · subst hi1; simp [f₁, hb₁, hT1]
    · by_cases hi2 : i = f₂
      · subst hi2; simp [f₂, hb₂, hT2]
      · have hnot : i ∉ ({f₁, f₂} : Finset (Fin n)) := by simp [hi1, hi2]
        rw [hv i hnot]
        simp [hother i hi1 hi2]
  cases hv1 : v f₁ <;> cases hv2 : v f₂
  · convert h00 using 1
    exact hv_eq hv1 hv2 (fun _ _ _ ↦ Iff.rfl) (by simp [hj₁S]) (by simp [hj₂S])
  · convert h01 using 1
    refine hv_eq hv1 hv2 (fun i _ hi2 ↦ ?_) (by simp [hj₁S, hne]) (by simp)
    simp [Fin.ext_iff, f₂] at hi2
    simp [hi2]
  · convert h10 using 1
    refine hv_eq hv1 hv2 (fun i hi1 _ ↦ ?_) (by simp) (by simp [hj₂S, hne.symm])
    simp [Fin.ext_iff, f₁] at hi1
    simp [hi1]
  · convert h11 using 1
    refine hv_eq hv1 hv2 (fun i hi1 hi2 ↦ ?_) (by simp) (by simp)
    simp [Fin.ext_iff, f₁, f₂] at hi1 hi2
    simp [hi1, hi2]

/-! ### Bootstrap infection chain helpers -/

private theorem mem_step_of_triple {n k : ℕ} {S : Finset (Fin n → Bool)}
    {p₁ p₂ p₃ v : Fin n → Bool}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S)
    (h12 : 1 ≤ hammingDist p₁ p₂) (h13 : 1 ≤ hammingDist p₁ p₃) (h23 : 1 ≤ hammingDist p₂ p₃)
    (hv1 : 1 ≤ hammingDist p₁ v ∧ hammingDist p₁ v ≤ k)
    (hv2 : 1 ≤ hammingDist p₂ v ∧ hammingDist p₂ v ≤ k)
    (hv3 : 1 ≤ hammingDist p₃ v ∧ hammingDist p₃ v ≤ k) :
    v ∈ (qnkGraph n k).neighborBootstrapStep 3 S := by
  classical
  have ne12 : p₁ ≠ p₂ := fun h ↦ by subst h; simp at h12
  have ne13 : p₁ ≠ p₃ := fun h ↦ by subst h; simp at h13
  have ne23 : p₂ ≠ p₃ := fun h ↦ by subst h; simp at h23
  have nev1 : p₁ ≠ v := fun h ↦ by subst h; simp at hv1
  have nev2 : p₂ ≠ v := fun h ↦ by subst h; simp at hv2
  have nev3 : p₃ ≠ v := fun h ↦ by subst h; simp at hv3
  rw [mem_neighborBootstrapStep_qnk]
  right
  have hsub : ({p₁, p₂, p₃} : Finset (Fin n → Bool)) ⊆
      S.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp₁, nev1, hv1.2⟩
    · exact Finset.mem_filter.mpr ⟨hp₂, nev2, hv2.2⟩
    · exact Finset.mem_filter.mpr ⟨hp₃, nev3, hv3.2⟩
  have hcard : ({p₁, p₂, p₃} : Finset (Fin n → Bool)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ne12, ne13]), Finset.card_pair ne23]
  exact hcard ▸ Finset.card_le_card hsub

private theorem mem_step_or_triple {n k : ℕ} {S : Finset (Fin n → Bool)}
    {p₁ p₂ p₃ v : Fin n → Bool}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S)
    (h : v ∈ S ∨
      (1 ≤ hammingDist p₁ p₂ ∧ 1 ≤ hammingDist p₁ p₃ ∧ 1 ≤ hammingDist p₂ p₃ ∧
       (1 ≤ hammingDist p₁ v ∧ hammingDist p₁ v ≤ k) ∧
       (1 ≤ hammingDist p₂ v ∧ hammingDist p₂ v ≤ k) ∧
       (1 ≤ hammingDist p₃ v ∧ hammingDist p₃ v ≤ k))) :
    v ∈ (qnkGraph n k).neighborBootstrapStep 3 S := by
  rcases h with hvS | ⟨h12, h13, h23, hv1, hv2, hv3⟩
  · exact SimpleGraph.subset_neighborBootstrapStep 3 S hvS
  · exact mem_step_of_triple hp₁ hp₂ hp₃ h12 h13 h23 hv1 hv2 hv3

private theorem insert_subset_step {n k : ℕ} {S : Finset (Fin n → Bool)} {v : Fin n → Bool}
    (hv : v ∈ (qnkGraph n k).neighborBootstrapStep 3 S) :
    insert v S ⊆ (qnkGraph n k).neighborBootstrapStep 3 S := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hwS
  · exact hv
  · exact SimpleGraph.subset_neighborBootstrapStep 3 S hwS

private theorem insert_subset_bootstrapSet_succ {n k t : ℕ} {A₀ S : Finset (Fin n → Bool)}
    {v : Fin n → Bool} (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (hv : v ∈ (qnkGraph n k).neighborBootstrapStep 3 S) :
    insert v S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ (t + 1) := by
  rw [SimpleGraph.neighborBootstrapSet_succ]
  exact (insert_subset_step hv).trans (SimpleGraph.neighborBootstrapStep_mono_set 3 hS)

/-! ### Canonicalization of three vertices by shift and coordinate permutation -/

private theorem hammingDist_hypercubePermIso {n k : ℕ} (π : Equiv.Perm (Fin n))
    (x y : Fin n → Bool) :
    hammingDist (hypercubePermIso (k := k) π x) (hypercubePermIso (k := k) π y) =
      hammingDist x y := by
  classical
  have himg : (Finset.univ.filter fun i : Fin n ↦
      hypercubePermIso (k := k) π x i ≠ hypercubePermIso (k := k) π y i).image π.symm =
      Finset.univ.filter fun j : Fin n ↦ x j ≠ y j := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      hypercubePermIso_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨π j, by simpa using hj, by simp⟩
  rw [hammingDist, hammingDist, ← himg,
    Finset.card_image_of_injective _ π.symm.injective]

private theorem exists_shift_perm_triple_raw {n : ℕ} (x₁ x₂ x₃ : Fin n → Bool) :
    ∃ (a : Fin n → Bool) (π : Equiv.Perm (Fin n)) (a₁ a₂ a₃ : ℕ),
      a₁ + a₂ + a₃ ≤ n ∧
      (∀ k, hypercubePermIso (k := k) π (hypercubeShiftIso (k := k) a x₁) = zeroVec n) ∧
      (∀ k, hypercubePermIso (k := k) π (hypercubeShiftIso (k := k) a x₂) =
        intervalVec n 0 (a₁ + a₂)) ∧
      (∀ k, hypercubePermIso (k := k) π (hypercubeShiftIso (k := k) a x₃) =
        intervalVec n a₁ (a₁ + a₂ + a₃)) ∧
      hammingDist x₁ x₂ = a₁ + a₂ ∧
      hammingDist x₁ x₃ = a₂ + a₃ ∧
      hammingDist x₂ x₃ = a₁ + a₃ := by
  classical
  let y₂ : Fin n → Bool := hypercubeShiftEquiv x₁ x₂
  let y₃ : Fin n → Bool := hypercubeShiftEquiv x₁ x₃
  let c₁ : Fin n → Fin 4 := fun i ↦
    if y₂ i then (if y₃ i then 1 else 0) else (if y₃ i then 2 else 3)
  let a₁ : ℕ := #{i : Fin n | c₁ i = 0}
  let a₂ : ℕ := #{i : Fin n | c₁ i = 1}
  let a₃ : ℕ := #{i : Fin n | c₁ i = 2}
  let a₀ : ℕ := #{i : Fin n | c₁ i = 3}
  have hsum₁ : a₁ + a₂ + a₃ + a₀ = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := c₁) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_four] at hcard
    change n = a₁ + a₂ + a₃ + a₀ at hcard
    exact hcard.symm
  have hle_n : a₁ + a₂ + a₃ ≤ n := by omega
  let c₂ : Fin n → Fin 4 := fun j ↦
    if j.1 < a₁ then 0 else if j.1 < a₁ + a₂ then 1 else if j.1 < a₁ + a₂ + a₃ then 2 else 3
  have hfiber_Ico : ∀ l u : ℕ, l ≤ u → u ≤ n →
      #{j : Fin n | l ≤ j.1 ∧ j.1 < u} = u - l := by
    intro l u hlu hun
    have heq : (Finset.univ.filter fun j : Fin n ↦ l ≤ j.1 ∧ j.1 < u) =
        (Finset.Ico l u).attachFin (fun m hm ↦ (Finset.mem_Ico.mp hm).2.trans_le hun) := by
      ext ⟨j, hj⟩
      simp [Finset.mem_Ico]
    rw [heq, Finset.card_attachFin, Nat.card_Ico]
  have hf0 : #{j : Fin n | c₂ j = 0} = a₁ := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ c₂ j = 0) =
        Finset.univ.filter fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 < a₁ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, c₂]
      split_ifs <;> simp_all
    rw [heq, hfiber_Ico 0 a₁ (Nat.zero_le _) (by omega), Nat.sub_zero]
  have hf1 : #{j : Fin n | c₂ j = 1} = a₂ := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ c₂ j = 1) =
        Finset.univ.filter fun j : Fin n ↦ a₁ ≤ j.1 ∧ j.1 < a₁ + a₂ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₂]
      split_ifs <;> simp_all
    rw [heq, hfiber_Ico a₁ (a₁ + a₂) (by omega) (by omega)]
    omega
  have hf2 : #{j : Fin n | c₂ j = 2} = a₃ := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ c₂ j = 2) =
        Finset.univ.filter fun j : Fin n ↦ a₁ + a₂ ≤ j.1 ∧ j.1 < a₁ + a₂ + a₃ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₂]
      split_ifs <;> simp_all
      omega
    rw [heq, hfiber_Ico (a₁ + a₂) (a₁ + a₂ + a₃) (by omega) hle_n]
    omega
  have hf3 : #{j : Fin n | c₂ j = 3} = a₀ := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := c₂) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_four, hf0, hf1, hf2] at hcard
    omega
  have hcard_fiber : ∀ t : Fin 4,
      Fintype.card {i : Fin n // c₁ i = t} = Fintype.card {j : Fin n // c₂ j = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases t
    · exact hf0.symm
    · exact hf1.symm
    · exact hf2.symm
    · exact hf3.symm
  let e : ∀ t : Fin 4, {i : Fin n // c₁ i = t} ≃ {j : Fin n // c₂ j = t} :=
    fun t ↦ Fintype.equivOfCardEq (hcard_fiber t)
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv c₁).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv c₂))
  have hc_symm : ∀ j : Fin n, c₁ (π.symm j) = c₂ j := by
    intro j
    have h1 : π.symm j = ((e (c₂ j)).symm ⟨j, rfl⟩).1 := rfl
    rw [h1]
    exact ((e (c₂ j)).symm ⟨j, rfl⟩).2
  have hy₂_eq : ∀ j : Fin n, y₂ (π.symm j) = intervalVec n 0 (a₁ + a₂) j := by
    intro j
    have hcj := hc_symm j
    have hiff : y₂ (π.symm j) = true ↔ c₁ (π.symm j) = 0 ∨ c₁ (π.symm j) = 1 := by
      dsimp [c₁]
      cases y₂ (π.symm j) <;> cases y₃ (π.symm j) <;> decide
    have hiff₂ : c₂ j = 0 ∨ c₂ j = 1 ↔ 0 ≤ j.1 ∧ j.1 < a₁ + a₂ := by
      dsimp [c₂]
      split_ifs <;> simp <;> omega
    rw [Bool.eq_iff_iff, hiff, hcj, hiff₂, intervalVec_apply, decide_eq_true_iff]
  have hy₃_eq : ∀ j : Fin n, y₃ (π.symm j) = intervalVec n a₁ (a₁ + a₂ + a₃) j := by
    intro j
    have hcj := hc_symm j
    have hiff : y₃ (π.symm j) = true ↔ c₁ (π.symm j) = 1 ∨ c₁ (π.symm j) = 2 := by
      dsimp [c₁]
      cases y₂ (π.symm j) <;> cases y₃ (π.symm j) <;> decide
    have hiff₂ : c₂ j = 1 ∨ c₂ j = 2 ↔ a₁ ≤ j.1 ∧ j.1 < a₁ + a₂ + a₃ := by
      dsimp [c₂]
      split_ifs <;> simp <;> omega
    rw [Bool.eq_iff_iff, hiff, hcj, hiff₂, intervalVec_apply, decide_eq_true_iff]
  refine ⟨x₁, π, a₁, a₂, a₃, hle_n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hypercubeShiftIso_self, hypercubePermIso_zeroVec]
  · intro k
    ext j
    rw [hypercubePermIso_apply, hypercubeShiftIso_apply]
    exact hy₂_eq j
  · intro k
    ext j
    rw [hypercubePermIso_apply, hypercubeShiftIso_apply]
    exact hy₃_eq j
  · have h12 : hammingDist x₁ x₂ = hammingDist (zeroVec n) (intervalVec n 0 (a₁ + a₂)) := by
      calc hammingDist x₁ x₂
          = hammingDist (hypercubeShiftIso (k := 2) x₁ x₁)
              (hypercubeShiftIso (k := 2) x₁ x₂) := by
            rw [hypercubeShiftIso_apply, hypercubeShiftIso_apply]
            exact (hammingDist_hypercubeShiftEquiv x₁ x₁ x₂).symm
        _ = hammingDist (hypercubePermIso (k := 2) π (hypercubeShiftIso (k := 2) x₁ x₁))
              (hypercubePermIso (k := 2) π (hypercubeShiftIso (k := 2) x₁ x₂)) :=
            (hammingDist_hypercubePermIso (k := 2) π _ _).symm
        _ = hammingDist (zeroVec n) (intervalVec n 0 (a₁ + a₂)) := by
            rw [hypercubeShiftIso_self, hypercubePermIso_zeroVec]
            congr 1
            ext j
            rw [hypercubePermIso_apply, hypercubeShiftIso_apply]
            exact hy₂_eq j
    rw [h12, ← maskVec_empty, ← maskVec_Ico, ← Finset.Ico_self 0,
      hammingDist_maskVec_Ico (by omega) (by omega)]
    simp
  · have h13 : hammingDist x₁ x₃ = hammingDist (zeroVec n) (intervalVec n a₁ (a₁ + a₂ + a₃)) := by
      calc hammingDist x₁ x₃
          = hammingDist (hypercubeShiftIso (k := 2) x₁ x₁)
              (hypercubeShiftIso (k := 2) x₁ x₃) := by
            rw [hypercubeShiftIso_apply, hypercubeShiftIso_apply]
            exact (hammingDist_hypercubeShiftEquiv x₁ x₁ x₃).symm
        _ = hammingDist (hypercubePermIso (k := 2) π (hypercubeShiftIso (k := 2) x₁ x₁))
              (hypercubePermIso (k := 2) π (hypercubeShiftIso (k := 2) x₁ x₃)) :=
            (hammingDist_hypercubePermIso (k := 2) π _ _).symm
        _ = hammingDist (zeroVec n) (intervalVec n a₁ (a₁ + a₂ + a₃)) := by
            rw [hypercubeShiftIso_self, hypercubePermIso_zeroVec]
            congr 1
            ext j
            rw [hypercubePermIso_apply, hypercubeShiftIso_apply]
            exact hy₃_eq j
    rw [h13, ← maskVec_empty, ← maskVec_Ico, ← Finset.Ico_self 0,
      hammingDist_maskVec_Ico (by omega) hle_n]
    simp only [Nat.sub_zero, Nat.zero_add, min_eq_left (Nat.zero_le _)]
    omega
  · have h23 : hammingDist x₂ x₃ =
        hammingDist (intervalVec n 0 (a₁ + a₂)) (intervalVec n a₁ (a₁ + a₂ + a₃)) := by
      calc hammingDist x₂ x₃
          = hammingDist (hypercubeShiftIso (k := 2) x₁ x₂)
              (hypercubeShiftIso (k := 2) x₁ x₃) := by
            rw [hypercubeShiftIso_apply, hypercubeShiftIso_apply]
            exact (hammingDist_hypercubeShiftEquiv x₁ x₂ x₃).symm
        _ = hammingDist (hypercubePermIso (k := 2) π (hypercubeShiftIso (k := 2) x₁ x₂))
              (hypercubePermIso (k := 2) π (hypercubeShiftIso (k := 2) x₁ x₃)) :=
            (hammingDist_hypercubePermIso (k := 2) π _ _).symm
        _ = hammingDist (intervalVec n 0 (a₁ + a₂)) (intervalVec n a₁ (a₁ + a₂ + a₃)) := by
            congr 1 <;> ext j <;> rw [hypercubePermIso_apply, hypercubeShiftIso_apply]
            · exact hy₂_eq j
            · exact hy₃_eq j
    rw [h23, ← maskVec_Ico, ← maskVec_Ico, hammingDist_maskVec_Ico (by omega) hle_n]
    omega

private theorem exists_shift_perm_canon {n k : ℕ} {A₀ : Finset (Fin n → Bool)}
    {x₁ x₂ x₃ : Fin n → Bool} (hx₁ : x₁ ∈ A₀) (hx₂ : x₂ ∈ A₀) (hx₃ : x₃ ∈ A₀)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hd12 : hammingDist x₁ x₂ ≤ 2 * k) (hd13 : hammingDist x₁ x₃ ≤ 2 * k)
    (hd23 : hammingDist x₂ x₃ ≤ 2 * k) :
    ∃ (φ : qnkGraph n k ≃g qnkGraph n k) (a₁ a₂ a₃ : ℕ),
      a₁ + a₂ + a₃ ≤ n ∧ a₁ ≤ a₃ ∧
      0 < a₁ + a₂ ∧ 0 < a₂ + a₃ ∧ 0 < a₁ + a₃ ∧
      a₁ + a₂ ≤ 2 * k ∧ a₂ + a₃ ≤ 2 * k ∧ a₁ + a₃ ≤ 2 * k ∧
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} ⊆
        A₀.map φ.toEquiv.toEmbedding := by
  have hbuild : ∀ {u₁ u₂ u₃ : Fin n → Bool},
      u₁ ∈ A₀ → u₂ ∈ A₀ → u₃ ∈ A₀ → u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      hammingDist u₁ u₂ ≤ hammingDist u₁ u₃ →
      hammingDist u₁ u₂ ≤ 2 * k → hammingDist u₁ u₃ ≤ 2 * k → hammingDist u₂ u₃ ≤ 2 * k →
      ∃ (φ : qnkGraph n k ≃g qnkGraph n k) (a₁ a₂ a₃ : ℕ),
        a₁ + a₂ + a₃ ≤ n ∧ a₁ ≤ a₃ ∧
        0 < a₁ + a₂ ∧ 0 < a₂ + a₃ ∧ 0 < a₁ + a₃ ∧
        a₁ + a₂ ≤ 2 * k ∧ a₂ + a₃ ≤ 2 * k ∧ a₁ + a₃ ≤ 2 * k ∧
        {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} ⊆
          A₀.map φ.toEquiv.toEmbedding := by
    intro u₁ u₂ u₃ hu₁ hu₂ hu₃ hne12 hne13 hne23 hle hd12' hd13' hd23'
    obtain ⟨a, π, a₁, a₂, a₃, hlen, hφ1, hφ2, hφ3, he12, he13, he23⟩ :=
      exists_shift_perm_triple_raw u₁ u₂ u₃
    let φ : qnkGraph n k ≃g qnkGraph n k :=
      (hypercubeShiftIso (k := k) a).trans (hypercubePermIso (k := k) π)
    have hp12 : 0 < hammingDist u₁ u₂ := hammingDist_pos.mpr hne12
    have hp13 : 0 < hammingDist u₁ u₃ := hammingDist_pos.mpr hne13
    have hp23 : 0 < hammingDist u₂ u₃ := hammingDist_pos.mpr hne23
    refine ⟨φ, a₁, a₂, a₃, hlen, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · exact ⟨u₁, hu₁, hφ1 k⟩
    · exact ⟨u₂, hu₂, hφ2 k⟩
    · exact ⟨u₃, hu₃, hφ3 k⟩
  by_cases hle : hammingDist x₁ x₂ ≤ hammingDist x₁ x₃
  · exact hbuild hx₁ hx₂ hx₃ h12 h13 h23 hle hd12 hd13 hd23
  · rw [hammingDist_comm x₂ x₃] at hd23
    exact hbuild hx₁ hx₃ hx₂ h13 h12 h23.symm (Nat.le_of_not_ge hle) hd13 hd12 hd23

private theorem exists_shift_perm_sorted {n k : ℕ} {A₀ : Finset (Fin n → Bool)}
    {x₁ x₂ x₃ : Fin n → Bool} (hx₁ : x₁ ∈ A₀) (hx₂ : x₂ ∈ A₀) (hx₃ : x₃ ∈ A₀)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hd12 : hammingDist x₁ x₂ ≤ 2 * k) (hd13 : hammingDist x₁ x₃ ≤ 2 * k)
    (hd23 : hammingDist x₂ x₃ ≤ 2 * k) :
    ∃ (φ : qnkGraph n k ≃g qnkGraph n k) (a₁ a₂ a₃ : ℕ),
      a₁ + a₂ + a₃ ≤ n ∧ a₂ ≤ a₁ ∧ a₁ ≤ a₃ ∧
      0 < a₁ + a₂ ∧ 0 < a₂ + a₃ ∧ 0 < a₁ + a₃ ∧
      a₁ + a₂ ≤ 2 * k ∧ a₂ + a₃ ≤ 2 * k ∧ a₁ + a₃ ≤ 2 * k ∧
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} ⊆
        A₀.map φ.toEquiv.toEmbedding := by
  have hbuild : ∀ {u₁ u₂ u₃ : Fin n → Bool},
      u₁ ∈ A₀ → u₂ ∈ A₀ → u₃ ∈ A₀ → u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      hammingDist u₁ u₂ ≤ hammingDist u₁ u₃ →
      hammingDist u₁ u₃ ≤ hammingDist u₂ u₃ →
      hammingDist u₁ u₂ ≤ 2 * k → hammingDist u₁ u₃ ≤ 2 * k → hammingDist u₂ u₃ ≤ 2 * k →
      ∃ (φ : qnkGraph n k ≃g qnkGraph n k) (a₁ a₂ a₃ : ℕ),
        a₁ + a₂ + a₃ ≤ n ∧ a₂ ≤ a₁ ∧ a₁ ≤ a₃ ∧
        0 < a₁ + a₂ ∧ 0 < a₂ + a₃ ∧ 0 < a₁ + a₃ ∧
        a₁ + a₂ ≤ 2 * k ∧ a₂ + a₃ ≤ 2 * k ∧ a₁ + a₃ ≤ 2 * k ∧
        {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} ⊆
          A₀.map φ.toEquiv.toEmbedding := by
    intro u₁ u₂ u₃ hu₁ hu₂ hu₃ hne12 hne13 hne23 hle1 hle2 hd12' hd13' hd23'
    obtain ⟨a, π, a₁, a₂, a₃, hlen, hφ1, hφ2, hφ3, he12, he13, he23⟩ :=
      exists_shift_perm_triple_raw u₁ u₂ u₃
    let φ : qnkGraph n k ≃g qnkGraph n k :=
      (hypercubeShiftIso (k := k) a).trans (hypercubePermIso (k := k) π)
    have hp12 : 0 < hammingDist u₁ u₂ := hammingDist_pos.mpr hne12
    have hp13 : 0 < hammingDist u₁ u₃ := hammingDist_pos.mpr hne13
    have hp23 : 0 < hammingDist u₂ u₃ := hammingDist_pos.mpr hne23
    refine ⟨φ, a₁, a₂, a₃, hlen, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · exact ⟨u₁, hu₁, hφ1 k⟩
    · exact ⟨u₂, hu₂, hφ2 k⟩
    · exact ⟨u₃, hu₃, hφ3 k⟩
  rcases le_total (hammingDist x₁ x₂) (hammingDist x₁ x₃) with h12_13 | h13_12
  · rcases le_total (hammingDist x₁ x₃) (hammingDist x₂ x₃) with h13_23 | h23_13
    · exact hbuild hx₁ hx₂ hx₃ h12 h13 h23 h12_13 h13_23 hd12 hd13 hd23
    · rcases le_total (hammingDist x₁ x₂) (hammingDist x₂ x₃) with h12_23 | h23_12
      · exact hbuild hx₂ hx₁ hx₃ h12.symm h23 h13
          (by simpa only [hammingDist_comm] using h12_23)
          (by simpa only [hammingDist_comm] using h23_13)
          (by simpa only [hammingDist_comm] using hd12) hd23 hd13
      · exact hbuild hx₂ hx₃ hx₁ h23 h12.symm h13.symm
          (by simpa only [hammingDist_comm x₁ x₂] using h23_12)
          (by simpa only [hammingDist_comm] using h12_13) hd23
          (by simpa only [hammingDist_comm] using hd12)
          (by simpa only [hammingDist_comm] using hd13)
  · rcases le_total (hammingDist x₁ x₂) (hammingDist x₂ x₃) with h12_23 | h23_12
    · exact hbuild hx₁ hx₃ hx₂ h13 h12 h23.symm h13_12
        (by simpa only [hammingDist_comm] using h12_23) hd13 hd12
        (by simpa only [hammingDist_comm] using hd23)
    · rcases le_total (hammingDist x₁ x₃) (hammingDist x₂ x₃) with h13_23 | h23_13
      · exact hbuild hx₃ hx₁ hx₂ h13.symm h23.symm h12
          (by simpa only [hammingDist_comm] using h13_23)
          (by simpa only [hammingDist_comm] using h23_12)
          (by simpa only [hammingDist_comm] using hd13)
          (by simpa only [hammingDist_comm] using hd23) hd12
      · exact hbuild hx₃ hx₂ hx₁ h23.symm h13.symm h12.symm
          (by simpa only [hammingDist_comm] using h23_13)
          (by simpa only [hammingDist_comm] using h13_12)
          (by simpa only [hammingDist_comm] using hd23)
          (by simpa only [hammingDist_comm] using hd13)
          (by simpa only [hammingDist_comm] using hd12)

/-! ### Necessary condition (`→` direction) for `3`-neighbor percolation on `Q_{n,k}` -/

private theorem exists_good_triple_of_isNeighborPercolating {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {A₀ : Finset (Fin n → Bool)} (hperc : (qnkGraph n k).IsNeighborPercolating 3 A₀) :
    ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      hammingDist x₁ x₂ ≤ 2 * k ∧ hammingDist x₁ x₃ ≤ 2 * k ∧ hammingDist x₂ x₃ ≤ 2 * k := by
  classical
  by_contra hnone
  push Not at hnone
  let B : Finset (Fin n → Bool) := Finset.univ \ A₀
  have hB : B.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have huniv : A₀ = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hempty
    let x₁ : Fin n → Bool := zeroVec n
    let x₂ : Fin n → Bool := intervalVec n 0 1
    let x₃ : Fin n → Bool := intervalVec n 1 2
    have hx₁ : x₁ ∈ A₀ := huniv ▸ Finset.mem_univ _
    have hx₂ : x₂ ∈ A₀ := huniv ▸ Finset.mem_univ _
    have hx₃ : x₃ ∈ A₀ := huniv ▸ Finset.mem_univ _
    have hd12 : hammingDist x₁ x₂ = 1 := by
      dsimp [x₁, x₂]
      rw [← maskVec_empty, ← maskVec_Ico, ← Finset.Ico_self 0,
        hammingDist_maskVec_Ico (Nat.zero_le _) (by omega)]
      simp
    have hd13 : hammingDist x₁ x₃ = 1 := by
      dsimp [x₁, x₃]
      rw [← maskVec_empty, ← maskVec_Ico, ← Finset.Ico_self 0,
        hammingDist_maskVec_Ico (Nat.zero_le _) hn]
      simp
    have hd23 : hammingDist x₂ x₃ = 2 := by
      dsimp [x₂, x₃]
      rw [← maskVec_Ico, ← maskVec_Ico, hammingDist_maskVec_Ico (by omega) hn]
      simp
    have hne12 : x₁ ≠ x₂ := hammingDist_pos.mp (by omega)
    have hne13 : x₁ ≠ x₃ := hammingDist_pos.mp (by omega)
    have hne23 : x₂ ≠ x₃ := hammingDist_pos.mp (by omega)
    have := hnone x₁ hx₁ x₂ hx₂ x₃ hx₃ hne12 hne13 hne23 (by omega) (by omega)
    omega
  have hlt : ∀ v ∈ B, #{w ∈ Finset.univ \ B | w ≠ v ∧ hammingDist w v ≤ k} < 3 := by
    intro v _
    by_contra hge
    push Not at hge
    have heq : Finset.univ \ B = A₀ := by
      ext w
      simp [B]
    rw [heq] at hge
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, hSeq⟩ := Finset.card_eq_three.mp hScard
    have hp₁ := Finset.mem_filter.mp (hSsub (hSeq.symm ▸ Finset.mem_insert_self p₁ {p₂, p₃}))
    have hp₂ := Finset.mem_filter.mp
      (hSsub (hSeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃})))
    have hp₃ := Finset.mem_filter.mp
      (hSsub (hSeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self p₃))))
    have d12 : hammingDist p₁ p₂ ≤ 2 * k := by
      have := hammingDist_triangle p₁ v p₂
      rw [hammingDist_comm v p₂] at this
      omega
    have d13 : hammingDist p₁ p₃ ≤ 2 * k := by
      have := hammingDist_triangle p₁ v p₃
      rw [hammingDist_comm v p₃] at this
      omega
    have d23 : hammingDist p₂ p₃ ≤ 2 * k := by
      have := hammingDist_triangle p₂ v p₃
      rw [hammingDist_comm v p₃] at this
      omega
    exact (hnone p₁ hp₁.1 p₂ hp₂.1 p₃ hp₃.1 hp12 hp13 hp23 d12 d13).not_ge d23
  exact not_isNeighborPercolating_qnk_of_closed_compl hB disjoint_sdiff_self_right hlt hperc

/-! ### `Ico` infection step and 2-subcube finishers -/

private theorem ico_step_or {n k t : ℕ} {A₀ S : Finset (Fin n → Bool)}
    (a₁ b₁ a₂ b₂ a₃ b₃ l u : ℕ)
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (hp₁ : maskVec n (Finset.Ico a₁ b₁) ∈ S)
    (hp₂ : maskVec n (Finset.Ico a₂ b₂) ∈ S)
    (hp₃ : maskVec n (Finset.Ico a₃ b₃) ∈ S)
    (hcond : maskVec n (Finset.Ico l u) ∈ S ∨
      (b₁ ≤ n ∧ b₂ ≤ n ∧ b₃ ≤ n ∧ u ≤ n ∧
       1 ≤ (b₁ - a₁) + (b₂ - a₂) - 2 * (min b₁ b₂ - max a₁ a₂) ∧
       1 ≤ (b₁ - a₁) + (b₃ - a₃) - 2 * (min b₁ b₃ - max a₁ a₃) ∧
       1 ≤ (b₂ - a₂) + (b₃ - a₃) - 2 * (min b₂ b₃ - max a₂ a₃) ∧
       1 ≤ (b₁ - a₁) + (u - l) - 2 * (min b₁ u - max a₁ l) ∧
       (b₁ - a₁) + (u - l) - 2 * (min b₁ u - max a₁ l) ≤ k ∧
       1 ≤ (b₂ - a₂) + (u - l) - 2 * (min b₂ u - max a₂ l) ∧
       (b₂ - a₂) + (u - l) - 2 * (min b₂ u - max a₂ l) ≤ k ∧
       1 ≤ (b₃ - a₃) + (u - l) - 2 * (min b₃ u - max a₃ l) ∧
       (b₃ - a₃) + (u - l) - 2 * (min b₃ u - max a₃ l) ≤ k)) :
    insert (maskVec n (Finset.Ico l u)) S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ (t + 1) := by
  refine insert_subset_bootstrapSet_succ hS (mem_step_or_triple hp₁ hp₂ hp₃ ?_)
  rcases hcond with hmem | ⟨hb₁, hb₂, hb₃, hu, h12, h13, h23, h1l, h1u, h2l, h2u, h3l, h3u⟩
  · exact Or.inl hmem
  · right
    rw [hammingDist_maskVec_Ico hb₁ hb₂, hammingDist_maskVec_Ico hb₁ hb₃,
      hammingDist_maskVec_Ico hb₂ hb₃, hammingDist_maskVec_Ico hb₁ hu,
      hammingDist_maskVec_Ico hb₂ hu, hammingDist_maskVec_Ico hb₃ hu]
    exact ⟨h12, h13, h23, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩

private theorem ico_step {n k t : ℕ} {A₀ S : Finset (Fin n → Bool)}
    (a₁ b₁ a₂ b₂ a₃ b₃ l u : ℕ)
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (hp₁ : maskVec n (Finset.Ico a₁ b₁) ∈ S)
    (hp₂ : maskVec n (Finset.Ico a₂ b₂) ∈ S)
    (hp₃ : maskVec n (Finset.Ico a₃ b₃) ∈ S)
    (har : b₁ ≤ n ∧ b₂ ≤ n ∧ b₃ ≤ n ∧ u ≤ n ∧
      1 ≤ (b₁ - a₁) + (b₂ - a₂) - 2 * (min b₁ b₂ - max a₁ a₂) ∧
      1 ≤ (b₁ - a₁) + (b₃ - a₃) - 2 * (min b₁ b₃ - max a₁ a₃) ∧
      1 ≤ (b₂ - a₂) + (b₃ - a₃) - 2 * (min b₂ b₃ - max a₂ a₃) ∧
      1 ≤ (b₁ - a₁) + (u - l) - 2 * (min b₁ u - max a₁ l) ∧
      (b₁ - a₁) + (u - l) - 2 * (min b₁ u - max a₁ l) ≤ k ∧
      1 ≤ (b₂ - a₂) + (u - l) - 2 * (min b₂ u - max a₂ l) ∧
      (b₂ - a₂) + (u - l) - 2 * (min b₂ u - max a₂ l) ≤ k ∧
      1 ≤ (b₃ - a₃) + (u - l) - 2 * (min b₃ u - max a₃ l) ∧
      (b₃ - a₃) + (u - l) - 2 * (min b₃ u - max a₃ l) ≤ k) :
    insert (maskVec n (Finset.Ico l u)) S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ (t + 1) :=
  ico_step_or a₁ b₁ a₂ b₂ a₃ b₃ l u hS hp₁ hp₂ hp₃ (Or.inr har)

private theorem ico_to_insert_step {n k t : ℕ} {A₀ S : Finset (Fin n → Bool)}
    (a₁ b₁ a₂ b₂ a₃ b₃ j l u : ℕ)
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (hp₁ : maskVec n (Finset.Ico a₁ b₁) ∈ S)
    (hp₂ : maskVec n (Finset.Ico a₂ b₂) ∈ S)
    (hp₃ : maskVec n (Finset.Ico a₃ b₃) ∈ S)
    (hjlu : j ∉ Finset.Ico l u)
    (har : b₁ ≤ n ∧ b₂ ≤ n ∧ b₃ ≤ n ∧ j < n ∧ u ≤ n ∧
      1 ≤ (b₁ - a₁) + (b₂ - a₂) - 2 * (min b₁ b₂ - max a₁ a₂) ∧
      1 ≤ (b₁ - a₁) + (b₃ - a₃) - 2 * (min b₁ b₃ - max a₁ a₃) ∧
      1 ≤ (b₂ - a₂) + (b₃ - a₃) - 2 * (min b₂ b₃ - max a₂ a₃) ∧
      1 ≤ (u - l + 1) + (b₁ - a₁) -
        2 * ((min u b₁ - max l a₁) + if a₁ ≤ j ∧ j < b₁ then 1 else 0) ∧
      (u - l + 1) + (b₁ - a₁) -
        2 * ((min u b₁ - max l a₁) + if a₁ ≤ j ∧ j < b₁ then 1 else 0) ≤ k ∧
      1 ≤ (u - l + 1) + (b₂ - a₂) -
        2 * ((min u b₂ - max l a₂) + if a₂ ≤ j ∧ j < b₂ then 1 else 0) ∧
      (u - l + 1) + (b₂ - a₂) -
        2 * ((min u b₂ - max l a₂) + if a₂ ≤ j ∧ j < b₂ then 1 else 0) ≤ k ∧
      1 ≤ (u - l + 1) + (b₃ - a₃) -
        2 * ((min u b₃ - max l a₃) + if a₃ ≤ j ∧ j < b₃ then 1 else 0) ∧
      (u - l + 1) + (b₃ - a₃) -
        2 * ((min u b₃ - max l a₃) + if a₃ ≤ j ∧ j < b₃ then 1 else 0) ≤ k) :
    insert (maskVec n (insert j (Finset.Ico l u))) S ⊆
      (qnkGraph n k).neighborBootstrapSet 3 A₀ (t + 1) := by
  rcases har with ⟨hb₁, hb₂, hb₃, hj, hu, h12, h13, h23, h1l, h1u, h2l, h2u, h3l, h3u⟩
  refine insert_subset_bootstrapSet_succ hS (mem_step_of_triple hp₁ hp₂ hp₃ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hammingDist_maskVec_Ico hb₁ hb₂]; exact h12
  · rw [hammingDist_maskVec_Ico hb₁ hb₃]; exact h13
  · rw [hammingDist_maskVec_Ico hb₂ hb₃]; exact h23
  · rw [hammingDist_maskVec_Ico_insert hj hjlu hb₁ hu]; exact ⟨h1l, h1u⟩
  · rw [hammingDist_maskVec_Ico_insert hj hjlu hb₂ hu]; exact ⟨h2l, h2u⟩
  · rw [hammingDist_maskVec_Ico_insert hj hjlu hb₃ hu]; exact ⟨h3l, h3u⟩

private theorem insert_ico_to_ico_step {n k t : ℕ} {A₀ S : Finset (Fin n → Bool)}
    (a₁ b₁ a₂ b₂ j₃ a₃ b₃ l u : ℕ)
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (hp₁ : maskVec n (Finset.Ico a₁ b₁) ∈ S)
    (hp₂ : maskVec n (Finset.Ico a₂ b₂) ∈ S)
    (hp₃ : maskVec n (insert j₃ (Finset.Ico a₃ b₃)) ∈ S)
    (hj₃ab : j₃ ∉ Finset.Ico a₃ b₃)
    (har : b₁ ≤ n ∧ b₂ ≤ n ∧ j₃ < n ∧ b₃ ≤ n ∧ u ≤ n ∧
      1 ≤ (b₁ - a₁) + (b₂ - a₂) - 2 * (min b₁ b₂ - max a₁ a₂) ∧
      1 ≤ (b₃ - a₃ + 1) + (b₁ - a₁) -
        2 * ((min b₃ b₁ - max a₃ a₁) + if a₁ ≤ j₃ ∧ j₃ < b₁ then 1 else 0) ∧
      1 ≤ (b₃ - a₃ + 1) + (b₂ - a₂) -
        2 * ((min b₃ b₂ - max a₃ a₂) + if a₂ ≤ j₃ ∧ j₃ < b₂ then 1 else 0) ∧
      1 ≤ (b₁ - a₁) + (u - l) - 2 * (min b₁ u - max a₁ l) ∧
      (b₁ - a₁) + (u - l) - 2 * (min b₁ u - max a₁ l) ≤ k ∧
      1 ≤ (b₂ - a₂) + (u - l) - 2 * (min b₂ u - max a₂ l) ∧
      (b₂ - a₂) + (u - l) - 2 * (min b₂ u - max a₂ l) ≤ k ∧
      1 ≤ (b₃ - a₃ + 1) + (u - l) -
        2 * ((min b₃ u - max a₃ l) + if l ≤ j₃ ∧ j₃ < u then 1 else 0) ∧
      (b₃ - a₃ + 1) + (u - l) -
        2 * ((min b₃ u - max a₃ l) + if l ≤ j₃ ∧ j₃ < u then 1 else 0) ≤ k) :
    insert (maskVec n (Finset.Ico l u)) S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ (t + 1) := by
  rcases har with ⟨hb₁, hb₂, hj₃, hb₃, hu, h12, h31, h32, h1l, h1u, h2l, h2u, h3l, h3u⟩
  refine insert_subset_bootstrapSet_succ hS (mem_step_of_triple hp₁ hp₂ hp₃ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hammingDist_maskVec_Ico hb₁ hb₂]; exact h12
  · rw [hammingDist_maskVec_Ico_insert hj₃ hj₃ab hb₁ hb₃]; exact h31
  · rw [hammingDist_maskVec_Ico_insert hj₃ hj₃ab hb₂ hb₃]; exact h32
  · rw [hammingDist_maskVec_Ico hb₁ hu]; exact ⟨h1l, h1u⟩
  · rw [hammingDist_maskVec_Ico hb₂ hu]; exact ⟨h2l, h2u⟩
  · rw [hammingDist_maskVec_insert_Ico hj₃ hj₃ab hb₃ hu]; exact ⟨h3l, h3u⟩

private theorem percolate_of_twoSubcube_Ico {n k t : ℕ} (hk : 2 ≤ k)
    {A₀ S : Finset (Fin n → Bool)}
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (l u j₁ j₂ : ℕ)
    (hj₁ : j₁ < n) (hj₂ : j₂ < n) (hne : j₁ ≠ j₂)
    (hj₁S : j₁ ∉ Finset.Ico l u) (hj₂S : j₂ ∉ Finset.Ico l u)
    (h00 : maskVec n (Finset.Ico l u) ∈ S)
    (h10 : maskVec n (insert j₁ (Finset.Ico l u)) ∈ S)
    (h01 : maskVec n (insert j₂ (Finset.Ico l u)) ∈ S)
    (h11 : maskVec n (insert j₁ (insert j₂ (Finset.Ico l u))) ∈ S) :
    (qnkGraph n k).IsNeighborPercolating 3 A₀ :=
  isNeighborPercolating_of_subset_neighborBootstrapSet hS
    (percolate_of_twoSubcube_maskVec hk hj₁ hj₂ hne hj₁S hj₂S h00 h10 h01 h11)

private theorem percolate_Ico_adj {n k t : ℕ} (hk : 2 ≤ k)
    {A₀ S : Finset (Fin n → Bool)}
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (l u : ℕ) (hl : 0 < l) (hlu : l ≤ u) (hu : u + 1 ≤ n)
    (h00 : maskVec n (Finset.Ico l u) ∈ S)
    (h10 : maskVec n (Finset.Ico (l - 1) u) ∈ S)
    (h01 : maskVec n (Finset.Ico l (u + 1)) ∈ S)
    (h11 : maskVec n (Finset.Ico (l - 1) (u + 1)) ∈ S) :
    (qnkGraph n k).IsNeighborPercolating 3 A₀ := by
  refine percolate_of_twoSubcube_Ico hk hS l u (l - 1) u (by omega) (by omega) (by omega)
    (by simp [Finset.mem_Ico]; omega) (by simp [Finset.mem_Ico]) h00 ?_ ?_ ?_
  · rw [insert_Ico_eq_left (by omega) hlu]; exact h10
  · rw [insert_Ico_eq_right rfl hlu]; exact h01
  · rw [insert_Ico_eq_both (by omega) rfl hlu]; exact h11

private theorem percolate_zero_adj {n k t : ℕ} (hk : 2 ≤ k)
    {A₀ S : Finset (Fin n → Bool)}
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (j : ℕ) (hj : j + 2 ≤ n)
    (h00 : maskVec n (Finset.Ico 0 0) ∈ S)
    (h10 : maskVec n (Finset.Ico j (j + 1)) ∈ S)
    (h01 : maskVec n (Finset.Ico (j + 1) (j + 2)) ∈ S)
    (h11 : maskVec n (Finset.Ico j (j + 2)) ∈ S) :
    (qnkGraph n k).IsNeighborPercolating 3 A₀ := by
  refine percolate_of_twoSubcube_Ico hk hS 0 0 j (j + 1) (by omega) (by omega) (by omega)
    (by simp) (by simp) h00 ?_ ?_ ?_
  · have : insert j (Finset.Ico 0 0) = Finset.Ico j (j + 1) := by ext x; simp
    rw [this]; exact h10
  · have : insert (j + 1) (Finset.Ico 0 0) = Finset.Ico (j + 1) (j + 2) := by ext x; simp
    rw [this]; exact h01
  · have : insert j (insert (j + 1) (Finset.Ico 0 0)) = Finset.Ico j (j + 2) := by
      ext x; simp; omega
    rw [this]; exact h11

private theorem percolate_Ico_right2 {n k t : ℕ} (hk : 2 ≤ k)
    {A₀ S : Finset (Fin n → Bool)}
    (hS : S ⊆ (qnkGraph n k).neighborBootstrapSet 3 A₀ t)
    (l u : ℕ) (hlu : l ≤ u) (hu : u + 2 ≤ n)
    (h00 : maskVec n (Finset.Ico l u) ∈ S)
    (h10 : maskVec n (Finset.Ico l (u + 1)) ∈ S)
    (h01 : maskVec n (insert (u + 1) (Finset.Ico l u)) ∈ S)
    (h11 : maskVec n (Finset.Ico l (u + 2)) ∈ S) :
    (qnkGraph n k).IsNeighborPercolating 3 A₀ := by
  refine percolate_of_twoSubcube_Ico hk hS l u u (u + 1) (by omega) (by omega) (by omega)
    (by simp [Finset.mem_Ico]) (by simp [Finset.mem_Ico]) h00 ?_ h01 ?_
  · rw [insert_Ico_eq_right rfl hlu]; exact h10
  · have : insert u (insert (u + 1) (Finset.Ico l u)) = Finset.Ico l (u + 2) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [this]; exact h11

private theorem canon_triple_subset_bootstrapSet_zero {n k a₁ a₂ a₃ : ℕ} :
    ({maskVec n (Finset.Ico 0 0), maskVec n (Finset.Ico 0 (a₁ + a₂)),
        maskVec n (Finset.Ico a₁ (a₁ + a₂ + a₃))} : Finset (Fin n → Bool)) ⊆
      (qnkGraph n k).neighborBootstrapSet 3
        {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} 0 := by
  rw [SimpleGraph.neighborBootstrapSet_zero, maskVec_Ico, maskVec_Ico, maskVec_Ico,
    intervalVec_zero_zero]

/-! ### Case `k = 2` -/

private theorem canon_percolate_k_two {n a₁ a₂ a₃ : ℕ}
    (hle : a₁ + a₂ + a₃ ≤ n) (ha21 : a₂ ≤ a₁) (ha13 : a₁ ≤ a₃)
    (hd12p : 0 < a₁ + a₂) (hd13p : 0 < a₂ + a₃) (hd23p : 0 < a₁ + a₃)
    (hd12 : a₁ + a₂ ≤ 4) (hd13 : a₂ + a₃ ≤ 4) (hd23 : a₁ + a₃ ≤ 4) :
    (qnkGraph n 2).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := 2)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  have ha1_ge : 1 ≤ a₁ := by omega
  have ha1_le : a₁ ≤ 2 := by omega
  have ha3_le : a₃ ≤ 3 := by omega
  interval_cases a₁
  · interval_cases a₂
    · interval_cases a₃
      · -- Case 1: (1, 0, 1)
        have h1 := ico_step 0 0 0 1 1 2 0 2 hS0 (by simp) (by simp) (by simp) (by omega)
        exact percolate_zero_adj (by omega) h1 0 (by omega) (by simp) (by simp) (by simp)
          (by simp)
      · -- Case 4: (1, 0, 2)
        have h1 := ico_step 0 0 0 1 1 3 1 2 hS0 (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_step 0 0 0 1 1 2 0 2 h1 (by simp) (by simp) (by simp) (by omega)
        exact percolate_zero_adj (by omega) h2 0 (by omega) (by simp) (by simp) (by simp)
          (by simp)
      · -- Case 8: (1, 0, 3)
        have h1 := ico_step 0 0 0 1 1 4 1 2 hS0 (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_step 0 0 0 1 1 4 2 3 h1 (by simp) (by simp) (by simp) (by omega)
        have h3 := ico_step 0 0 1 2 2 3 1 3 h2 (by simp) (by simp) (by simp) (by omega)
        exact percolate_zero_adj (by omega) h3 1 (by omega) (by simp) (by simp) (by simp)
          (by simp)
    · interval_cases a₃
      · -- Case 2: (1, 1, 1)
        have h1 := ico_step 0 0 0 2 1 3 1 2 hS0 (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_step 0 2 1 3 1 2 0 3 h1 (by simp) (by simp) (by simp) (by omega)
        exact percolate_Ico_adj (by omega) h2 1 2 (by omega) (by omega) (by omega)
          (by simp) (by simp) (by simp) (by simp)
      · -- Case 5: (1, 1, 2)
        have h1 := ico_step 0 0 0 2 1 4 1 2 hS0 (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_step 0 2 1 4 1 2 0 3 h1 (by simp) (by simp) (by simp) (by omega)
        have h3 := ico_step 1 4 1 2 0 3 1 3 h2 (by simp) (by simp) (by simp) (by omega)
        exact percolate_Ico_adj (by omega) h3 1 2 (by omega) (by omega) (by omega)
          (by simp) (by simp) (by simp) (by simp)
      · -- Case 7: (1, 1, 3)
        have h1 := ico_step 0 0 0 2 1 5 1 3 hS0 (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_step 0 0 0 2 1 3 1 2 h1 (by simp) (by simp) (by simp) (by omega)
        have h3 := ico_step 0 0 1 3 1 2 2 3 h2 (by simp) (by simp) (by simp) (by omega)
        exact percolate_zero_adj (by omega) h3 1 (by omega) (by simp) (by simp) (by simp)
          (by simp)
  · have ha3_eq : a₃ = 2 := by omega
    subst ha3_eq
    interval_cases a₂
    · -- Case 3: (2, 0, 2)
      have h1 := ico_step 0 0 0 2 2 4 1 3 hS0 (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 0 2 4 1 3 2 3 h1 (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step 0 0 2 4 2 3 3 4 h2 (by simp) (by simp) (by simp) (by omega)
      exact percolate_zero_adj (by omega) h3 2 (by omega) (by simp) (by simp) (by simp)
        (by simp)
    · -- Case 9: (2, 1, 2)
      have h1 := ico_step 0 0 0 3 2 5 2 3 hS0 (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 0 0 3 2 3 1 3 h1 (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step 0 0 2 3 1 3 1 2 h2 (by simp) (by simp) (by simp) (by omega)
      exact percolate_zero_adj (by omega) h3 1 (by omega) (by simp) (by simp) (by simp)
        (by simp)
    · -- Case 6: (2, 2, 2)
      have h1 := ico_step 0 0 0 4 2 6 2 4 hS0 (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 4 2 6 2 4 1 5 h1 (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step 2 6 2 4 1 5 2 5 h2 (by simp) (by simp) (by simp) (by omega)
      have h4 := ico_step 2 4 1 5 2 5 1 4 h3 (by simp) (by simp) (by simp) (by omega)
      exact percolate_Ico_adj (by omega) h4 2 4 (by omega) (by omega) (by omega)
        (by simp) (by simp) (by simp) (by simp)

/-- Exact combinatorial characterization of $3$-neighbor bootstrap percolation on $Q_{n,2}$
($n \ge 2$): an initial set $\mathcal{A}_0$ percolates if and only if it contains three distinct
vertices with pairwise Hamming distances at most $4$. -/
theorem isNeighborPercolating_three_k_two_iff {n : ℕ} (hn : 2 ≤ n)
    {A₀ : Finset (Fin n → Bool)} :
    (qnkGraph n 2).IsNeighborPercolating 3 A₀ ↔
      ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀,
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        hammingDist x₁ x₂ ≤ 4 ∧ hammingDist x₁ x₃ ≤ 4 ∧ hammingDist x₂ x₃ ≤ 4 := by
  constructor
  · intro hperc
    simpa using exists_good_triple_of_isNeighborPercolating (by omega : 2 ≤ 2) hn hperc
  · rintro ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23, hd12, hd13, hd23⟩
    obtain ⟨φ, a₁, a₂, a₃, hlen, ha21, ha13, hp12, hp13, hp23, hq12, hq13, hq23, hsub⟩ :=
      exists_shift_perm_sorted (k := 2) hx₁ hx₂ hx₃ h12 h13 h23 hd12 hd13 hd23
    refine (SimpleGraph.Iso.isNeighborPercolating_iff φ).mp ?_
    exact SimpleGraph.IsNeighborPercolating.mono
      (canon_percolate_k_two hlen ha21 ha13 hp12 hp13 hp23 hq12 hq13 hq23) hsub

/-! ### General `k ≥ 3` -/

private theorem canon_percolate_l1_l2_pos {n k a₁ a₂ a₃ l₁ l₂ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl1a : l₁ < a₁) (hl2a : l₂ < a₃)
    (hc1 : l₁ + l₂ + a₂ ≤ k) (hc2 : 1 ≤ l₁ + a₃ - l₂) (hc2' : l₁ + a₃ - l₂ ≤ k)
    (hc3 : l₂ + a₁ - l₁ ≤ k) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := k)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  have h1 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) (a₁ - l₁) (a₁ + a₂ + l₂) hS0
    (by simp) (by simp) (by simp) (by omega)
  have h2 := ico_step 0 0 a₁ (a₁ + a₂ + a₃) (a₁ - l₁) (a₁ + a₂ + l₂)
    (a₁ - l₁ + 1) (a₁ + a₂ + l₂) h1 (by simp) (by simp) (by simp) (by omega)
  have h3 := ico_step 0 0 0 (a₁ + a₂) (a₁ - l₁) (a₁ + a₂ + l₂)
    (a₁ - l₁) (a₁ + a₂ + l₂ - 1) h2 (by simp) (by simp) (by simp) (by omega)
  have h4 := ico_step (a₁ - l₁) (a₁ + a₂ + l₂) (a₁ - l₁ + 1) (a₁ + a₂ + l₂)
    (a₁ - l₁) (a₁ + a₂ + l₂ - 1) (a₁ - l₁ + 1) (a₁ + a₂ + l₂ - 1) h3
    (by simp) (by simp) (by simp) (by omega)
  exact percolate_Ico_adj (by omega) h4 (a₁ - l₁ + 1) (a₁ + a₂ + l₂ - 1)
    (by omega) (by omega) (by omega)
    (by simp)
    (by rw [show a₁ - l₁ + 1 - 1 = a₁ - l₁ by omega]; simp)
    (by rw [show a₁ + a₂ + l₂ - 1 + 1 = a₁ + a₂ + l₂ by omega]; simp)
    (by rw [show a₁ - l₁ + 1 - 1 = a₁ - l₁ by omega,
          show a₁ + a₂ + l₂ - 1 + 1 = a₁ + a₂ + l₂ by omega]; simp)

private theorem canon_percolate_l1_zero {n k a₁ a₂ a₃ l₂ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (hl2 : 2 ≤ l₂) (hl2a : l₂ < a₃)
    (hc1 : l₂ + a₂ ≤ k) (hc2 : 1 ≤ a₃ - l₂) (hc2' : a₃ - l₂ ≤ k) (hc3 : l₂ + a₁ ≤ k) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := k)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  have h1 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) a₁ (a₁ + a₂ + l₂) hS0
    (by simp) (by simp) (by simp) (by omega)
  have h2 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + l₂) a₁ (a₁ + a₂ + l₂ - 1) h1
    (by simp) (by simp) (by simp) (by omega)
  have h3 := ico_to_insert_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + l₂)
    (a₁ + a₂ + l₂ - 1) a₁ (a₁ + a₂ + l₂ - 2) h2 (by simp) (by simp) (by simp)
    (by simp; omega) (by split_ifs <;> omega)
  have h4 := insert_ico_to_ico_step a₁ (a₁ + a₂ + l₂) a₁ (a₁ + a₂ + l₂ - 1)
    (a₁ + a₂ + l₂ - 1) a₁ (a₁ + a₂ + l₂ - 2) a₁ (a₁ + a₂ + l₂ - 2) h3
    (by simp) (by simp) (by simp) (by simp; omega) (by split_ifs <;> omega)
  exact percolate_Ico_right2 (by omega) h4 a₁ (a₁ + a₂ + l₂ - 2)
    (by omega) (by omega)
    (by simp)
    (by rw [show a₁ + a₂ + l₂ - 2 + 1 = a₁ + a₂ + l₂ - 1 by omega]; simp)
    (by rw [show a₁ + a₂ + l₂ - 2 + 1 = a₁ + a₂ + l₂ - 1 by omega]; simp)
    (by rw [show a₁ + a₂ + l₂ - 2 + 2 = a₁ + a₂ + l₂ by omega]; simp)

private theorem canon_percolate_case1 {n k a₁ a₂ a₃ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n) (ha13 : a₁ ≤ a₃)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (hd12 : a₁ + a₂ ≤ 2 * k) (hd13 : a₂ + a₃ ≤ 2 * k) (hd23 : a₁ + a₃ ≤ 2 * k)
    (ha2 : k < a₂) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := k)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  by_cases ha1 : a₁ = 0
  · subst ha1
    -- Case 1.2: a₂ > k, a₁ = 0, a₃ > 0
    have h1 := ico_step 0 0 0 (0 + a₂) 0 (0 + a₂ + a₃) 0 k hS0
      (by simp) (by simp) (by simp) (by omega)
    have h2 := ico_step_or 0 (0 + a₂) 0 (0 + a₂ + a₃) 0 k 0 (k + 1) h1
      (by simp) (by simp) (by simp) (by
        by_cases ha2eq : a₂ = k + 1
        · left; subst ha2eq; simp
        · right; omega)
    have h3 := ico_step_or 0 (0 + a₂ + a₃) 0 k 0 (k + 1) 0 (k + 2) h2
      (by simp) (by simp) (by simp) (by
        by_cases ha3eq : a₂ + a₃ = k + 2
        · left; rw [show 0 + a₂ + a₃ = k + 2 by omega]; simp
        · right; omega)
    have h4 := ico_to_insert_step 0 k 0 (k + 1) 0 (k + 2) (k + 1) 0 k h3
      (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
    exact percolate_Ico_right2 (by omega) h4 0 k (Nat.zero_le k) (by omega)
      (by simp) (by simp) (by simp) (by simp)
  · -- Case 1.1: a₂ > k, a₁ > 0, a₃ > 0
    have h1 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) a₁ (a₁ + k) hS0
      (by simp) (by simp) (by simp) (by omega)
    have h2 := ico_to_insert_step 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) a₁ (a₁ + k)
      (a₁ + a₂) (a₁ - 1) (a₁ + k) h1 (by simp) (by simp) (by simp)
      (by simp; omega) (by split_ifs <;> omega)
    have h3 := insert_ico_to_ico_step 0 (a₁ + a₂) a₁ (a₁ + k)
      (a₁ + a₂) (a₁ - 1) (a₁ + k) (a₁ - 1) (a₁ + k) h2 (by simp) (by simp) (by simp)
      (by simp; omega) (by split_ifs <;> omega)
    have hx7 : maskVec n (insert (a₁ + a₂) (Finset.Ico a₁ (a₁ + k))) ∈
        (qnkGraph n k).neighborBootstrapStep 3
          (insert (maskVec n (Finset.Ico (a₁ - 1) (a₁ + k)))
            (insert (maskVec n (insert (a₁ + a₂) (Finset.Ico (a₁ - 1) (a₁ + k))))
              (insert (maskVec n (Finset.Ico a₁ (a₁ + k)))
                {maskVec n (Finset.Ico 0 0), maskVec n (Finset.Ico 0 (a₁ + a₂)),
                 maskVec n (Finset.Ico a₁ (a₁ + a₂ + a₃))}))) := by
      refine mem_step_of_triple (p₁ := maskVec n (Finset.Ico a₁ (a₁ + k)))
        (p₂ := maskVec n (insert (a₁ + a₂) (Finset.Ico (a₁ - 1) (a₁ + k))))
        (p₃ := maskVec n (Finset.Ico (a₁ - 1) (a₁ + k)))
        (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hammingDist_maskVec_Ico_insert (by omega) (by simp; omega)
          (by omega) (by omega)]
        split_ifs <;> omega
      · rw [hammingDist_maskVec_Ico (by omega) (by omega)]; omega
      · rw [hammingDist_maskVec_insert_Ico (by omega) (by simp; omega)
          (by omega) (by omega)]
        split_ifs <;> omega
      · rw [hammingDist_maskVec_Ico_insert (by omega) (by simp; omega)
          (by omega) (by omega)]
        split_ifs <;> omega
      · rw [hammingDist_maskVec_insert_both (by omega) (by simp; omega)
          (by simp; omega)
          (fun x hx ↦ (Finset.mem_Ico.mp hx).2.trans_le (by omega))
          (fun x hx ↦ (Finset.mem_Ico.mp hx).2.trans_le (by omega)),
          hammingDist_maskVec_Ico (by omega) (by omega)]
        omega
      · rw [hammingDist_maskVec_Ico_insert (by omega) (by simp; omega)
          (by omega) (by omega)]
        split_ifs <;> omega
    have h4 := insert_subset_bootstrapSet_succ h3 hx7
    refine percolate_of_twoSubcube_Ico (by omega) h4 a₁ (a₁ + k) (a₁ - 1) (a₁ + a₂)
      (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp) ?_ (by simp) ?_
    · rw [insert_Ico_eq_left (j := a₁ - 1) (l := a₁) (u := a₁ + k) (by omega) (by omega)]
      simp
    · rw [Finset.insert_comm (a₁ - 1) (a₁ + a₂),
        insert_Ico_eq_left (j := a₁ - 1) (l := a₁) (u := a₁ + k) (by omega) (by omega)]
      simp

private theorem canon_percolate_case2 {n k a₁ a₂ a₃ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n) (ha13 : a₁ ≤ a₃)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (hd12 : a₁ + a₂ ≤ 2 * k) (hd13 : a₂ + a₃ ≤ 2 * k) (hd23 : a₁ + a₃ ≤ 2 * k)
    (ha2 : a₂ = k) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  rw [ha2] at hle hp12 hp13 hd12 hd13 ⊢
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := k)
    (a₁ := a₁) (a₂ := k) (a₃ := a₃)
  by_cases ha1 : a₁ = 0
  · subst ha1
    by_cases ha3 : a₃ < k
    · -- Case 2.2: a₁ = 0, a₂ = k, 0 < a₃ < k
      have h1 := ico_step 0 0 0 (0 + k) 0 (0 + k + a₃) 0 (k - 1) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step_or 0 (0 + k) 0 (0 + k + a₃) 0 (k - 1) 0 (k + 1) h1
        (by simp) (by simp) (by simp) (by
          by_cases ha3eq : a₃ = 1
          · left; rw [show 0 + k + a₃ = k + 1 by omega]; simp
          · right; omega)
      have h3 := ico_to_insert_step 0 (0 + k) 0 (k - 1) 0 (k + 1) k 0 (k - 1) h2
        (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
      exact percolate_Ico_right2 (by omega) h3 0 (k - 1) (Nat.zero_le _) (by omega)
        (by simp) (by rw [show k - 1 + 1 = k by omega]; simp)
        (by rw [show k - 1 + 1 = k by omega]; simp)
        (by rw [show k - 1 + 2 = k + 1 by omega]; simp)
    · -- Case 2.2b: a₁ = 0, a₂ = k, a₃ = k
      have ha3_eq : a₃ = k := by omega
      rw [ha3_eq] at hle ha13 hp13 hp23 hd13 hd23 hS0 ⊢
      have h1 := ico_to_insert_step 0 0 0 (0 + k) 0 (0 + k + k) k 0 (k - 1) hS0
        (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
      have h2 := insert_ico_to_ico_step 0 0 0 (0 + k) k 0 (k - 1) 0 (k - 1) h1
        (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
      have h3 := insert_ico_to_ico_step 0 (0 + k) 0 (k - 1) k 0 (k - 1) 0 (k + 1) h2
        (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
      exact percolate_Ico_right2 (by omega) h3 0 (k - 1) (Nat.zero_le _) (by omega)
        (by simp) (by rw [show k - 1 + 1 = k by omega]; simp)
        (by rw [show k - 1 + 1 = k by omega]; simp)
        (by rw [show k - 1 + 2 = k + 1 by omega]; simp)
  · by_cases ha3 : a₃ < k
    · -- Case 2.1: 0 < a₁ ≤ k, a₂ = k, 0 < a₃ < k
      have h1 := ico_step 0 0 0 (a₁ + k) a₁ (a₁ + k + a₃) a₁ (a₁ + k) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step_or 0 (a₁ + k) a₁ (a₁ + k + a₃) a₁ (a₁ + k) (a₁ - 1) (a₁ + k) h1
        (by simp) (by simp) (by simp) (by
          by_cases ha1eq : a₁ = 1
          · left; subst ha1eq; simp
          · right; omega)
      have h3 := ico_step_or a₁ (a₁ + k + a₃) a₁ (a₁ + k) (a₁ - 1) (a₁ + k)
        a₁ (a₁ + k + 1) h2 (by simp) (by simp) (by simp) (by
          by_cases ha3eq : a₃ = 1
          · left; subst ha3eq; simp
          · right; omega)
      have h4 := ico_step a₁ (a₁ + k) (a₁ - 1) (a₁ + k) a₁ (a₁ + k + 1)
        (a₁ - 1) (a₁ + k + 1) h3 (by simp) (by simp) (by simp) (by omega)
      exact percolate_Ico_adj (by omega) h4 a₁ (a₁ + k) (by omega) (by omega) (by omega)
        (by simp) (by simp) (by simp) (by simp)
    · -- Case 2.4: 0 < a₁ ≤ k, a₂ = k, a₃ = k
      have ha3_eq : a₃ = k := by omega
      rw [ha3_eq] at hle ha13 hp13 hp23 hd13 hd23 hS0 ⊢
      have h1 := ico_step 0 0 0 (a₁ + k) a₁ (a₁ + k + k) a₁ (a₁ + k) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 (a₁ + k) a₁ (a₁ + k + k) a₁ (a₁ + k) (a₁ - 1) (a₁ + k + 1) h1
        (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step a₁ (a₁ + k + k) a₁ (a₁ + k) (a₁ - 1) (a₁ + k + 1)
        a₁ (a₁ + k + 1) h2 (by simp) (by simp) (by simp) (by omega)
      have h4 := ico_step a₁ (a₁ + k) (a₁ - 1) (a₁ + k + 1) a₁ (a₁ + k + 1)
        (a₁ - 1) (a₁ + k) h3 (by simp) (by simp) (by simp) (by omega)
      exact percolate_Ico_adj (by omega) h4 a₁ (a₁ + k) (by omega) (by omega) (by omega)
        (by simp) (by simp) (by simp) (by simp)

private theorem canon_percolate_case31 {n k a₁ a₂ a₃ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n) (ha13 : a₁ ≤ a₃)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (ha2 : a₂ < k) (ha13le : a₁ + a₃ ≤ k) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := k)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  by_cases ha1 : a₁ = 0
  · subst ha1
    by_cases ha3 : a₃ = 1
    · subst ha3
      -- Case 3.1.3 (a₃ = 1): a₁ = 0, a₂ > 0, a₃ = 1
      have h1 := ico_step_or 0 0 0 (0 + a₂) 0 (0 + a₂ + 1) 0 (a₂ - 1) hS0
        (by simp) (by simp) (by simp) (by
          by_cases ha2eq : a₂ = 1
          · left; subst ha2eq; simp
          · right; omega)
      have h2 := ico_to_insert_step 0 0 0 (0 + a₂) 0 (0 + a₂ + 1) a₂ 0 (a₂ - 1) h1
        (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
      exact percolate_Ico_right2 (by omega) h2 0 (a₂ - 1) (Nat.zero_le _) (by omega)
        (by simp) (by rw [show a₂ - 1 + 1 = a₂ by omega]; simp)
        (by rw [show a₂ - 1 + 1 = a₂ by omega]; simp)
        (by rw [show a₂ - 1 + 2 = a₂ + 1 by omega]; simp)
    · -- Case 3.1.3 (a₃ ≥ 2): a₁ = 0, a₂ > 0, a₃ ≥ 2
      have h1 := ico_step 0 0 0 (0 + a₂) 0 (0 + a₂ + a₃) 0 (a₂ + 1) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step_or 0 (0 + a₂) 0 (0 + a₂ + a₃) 0 (a₂ + 1) 0 (a₂ + 2) h1
        (by simp) (by simp) (by simp) (by
          by_cases ha3eq : a₃ = 2
          · left; rw [show 0 + a₂ + a₃ = a₂ + 2 by omega]; simp
          · right; omega)
      have h3 := ico_to_insert_step 0 (0 + a₂) 0 (0 + a₂ + a₃) 0 (a₂ + 1) (a₂ + 1) 0 a₂ h2
        (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
      exact percolate_Ico_right2 (by omega) h3 0 a₂ (Nat.zero_le _) (by omega)
        (by simp) (by simp) (by simp) (by simp)
  · by_cases ha2z : a₂ = 0
    · subst ha2z
      -- Case 3.1.2: a₁ > 0, a₂ = 0, a₃ > 0
      have h1 := ico_step_or 0 0 0 (a₁ + 0) a₁ (a₁ + 0 + a₃) 0 1 hS0
        (by simp) (by simp) (by simp) (by
          by_cases ha1eq : a₁ = 1
          · left; subst ha1eq; simp
          · right; omega)
      have h2 := ico_step_or 0 0 0 (a₁ + 0) a₁ (a₁ + 0 + a₃) 1 2 h1
        (by simp) (by simp) (by simp) (by
          by_cases h11 : a₁ = 1 ∧ a₃ = 1
          · left; rcases h11 with ⟨rfl, rfl⟩; simp
          · right; omega)
      have h3 := ico_step 0 0 0 1 1 2 0 2 h2 (by simp) (by simp) (by simp) (by omega)
      exact percolate_zero_adj (by omega) h3 0 (by omega) (by simp) (by simp) (by simp) (by simp)
    · -- Case 3.1.1: a₁ > 0, a₂ > 0, a₃ > 0
      have h1 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) a₁ (a₁ + a₂) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) a₁ (a₁ + a₂) (a₁ - 1) (a₁ + a₂ + 1) h1
        (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step_or a₁ (a₁ + a₂ + a₃) a₁ (a₁ + a₂) (a₁ - 1) (a₁ + a₂ + 1)
        a₁ (a₁ + a₂ + 1) h2 (by simp) (by simp) (by simp) (by
          by_cases ha3eq : a₃ = 1
          · left; subst ha3eq; simp
          · right; omega)
      have h4 := ico_step a₁ (a₁ + a₂) (a₁ - 1) (a₁ + a₂ + 1) a₁ (a₁ + a₂ + 1)
        (a₁ - 1) (a₁ + a₂) h3 (by simp) (by simp) (by simp) (by omega)
      exact percolate_Ico_adj (by omega) h4 a₁ (a₁ + a₂) (by omega) (by omega) (by omega)
        (by simp) (by simp) (by simp) (by simp)

private theorem canon_percolate_case32 {n k a₁ a₂ a₃ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n) (ha13 : a₁ ≤ a₃)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (hd12 : a₁ + a₂ ≤ 2 * k) (hd13 : a₂ + a₃ ≤ 2 * k) (hd23 : a₁ + a₃ ≤ 2 * k)
    (ha2 : a₂ < k) (ha13gt : k < a₁ + a₃) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  have hS0 := canon_triple_subset_bootstrapSet_zero (n := n) (k := k)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  by_cases ha3 : a₃ ≤ k
  · by_cases ha2z : a₂ = 0
    · subst ha2z
      -- Case 3.2.7: a₃ ≤ k, a₁ ≤ k, a₂ = 0, a₁ + a₃ > k
      have h1 := ico_step 0 0 0 (a₁ + 0) a₁ (a₁ + 0 + a₃) (a₁ - 1) (a₁ + 1) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 0 a₁ (a₁ + 0 + a₃) (a₁ - 1) (a₁ + 1) a₁ (a₁ + 1) h1
        (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step 0 0 (a₁ - 1) (a₁ + 1) a₁ (a₁ + 1) (a₁ - 1) a₁ h2
        (by simp) (by simp) (by simp) (by omega)
      exact percolate_zero_adj (by omega) h3 (a₁ - 1) (by omega)
        (by simp) (by rw [show a₁ - 1 + 1 = a₁ by omega]; simp)
        (by rw [show a₁ - 1 + 1 = a₁ by omega, show a₁ - 1 + 2 = a₁ + 1 by omega]; simp)
        (by rw [show a₁ - 1 + 2 = a₁ + 1 by omega]; simp)
    · -- Case 3.2.6: a₃ ≤ k, a₁ ≤ k, a₂ > 0, a₁ + a₃ > k
      have h1 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) a₁ (a₁ + a₂) hS0
        (by simp) (by simp) (by simp) (by omega)
      have h2 := ico_step 0 0 a₁ (a₁ + a₂ + a₃) a₁ (a₁ + a₂) a₁ (a₁ + a₂ + 1) h1
        (by simp) (by simp) (by simp) (by omega)
      have h3 := ico_step_or 0 (a₁ + a₂) a₁ (a₁ + a₂) a₁ (a₁ + a₂ + 1) (a₁ - 1) (a₁ + a₂) h2
        (by simp) (by simp) (by simp) (by
          by_cases ha1eq : a₁ = 1
          · left; subst ha1eq; simp
          · right; omega)
      have h4 := ico_step a₁ (a₁ + a₂) a₁ (a₁ + a₂ + 1) (a₁ - 1) (a₁ + a₂)
        (a₁ - 1) (a₁ + a₂ + 1) h3 (by simp) (by simp) (by simp) (by omega)
      exact percolate_Ico_adj (by omega) h4 a₁ (a₁ + a₂) (by omega) (by omega) (by omega)
        (by simp) (by simp) (by simp) (by simp)
  · by_cases ha2k : a₂ = k - 1
    · subst ha2k
      -- Case 3.2.5: a₃ > k, a₁ < k, a₂ = k - 1
      by_cases ha1z : a₁ = 0
      · subst ha1z
        have h1 := ico_step 0 0 0 (0 + (k - 1)) 0 (0 + (k - 1) + a₃) 0 k hS0
          (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_to_insert_step 0 0 0 (0 + (k - 1)) 0 (0 + (k - 1) + a₃) k 0 (k - 1) h1
          (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
        have h3 := insert_ico_to_ico_step 0 (0 + (k - 1) + a₃) 0 k k 0 (k - 1) 0 (k + 1) h2
          (by simp) (by simp) (by simp) (by simp) (by split_ifs <;> omega)
        exact percolate_Ico_right2 (by omega) h3 0 (k - 1) (Nat.zero_le _) (by omega)
          (by simp) (by rw [show k - 1 + 1 = k by omega]; simp)
          (by rw [show k - 1 + 1 = k by omega]; simp)
          (by rw [show k - 1 + 2 = k + 1 by omega]; simp)
      · have h1 := ico_step 0 0 0 (a₁ + (k - 1)) a₁ (a₁ + (k - 1) + a₃) a₁ (a₁ + k) hS0
          (by simp) (by simp) (by simp) (by omega)
        have h2 := ico_step 0 0 a₁ (a₁ + (k - 1) + a₃) a₁ (a₁ + k) (a₁ + 1) (a₁ + k + 1) h1
          (by simp) (by simp) (by simp) (by omega)
        have h3 := ico_step a₁ (a₁ + (k - 1) + a₃) a₁ (a₁ + k) (a₁ + 1) (a₁ + k + 1)
          a₁ (a₁ + k + 1) h2 (by simp) (by simp) (by simp) (by omega)
        have h4 := ico_step a₁ (a₁ + k) (a₁ + 1) (a₁ + k + 1) a₁ (a₁ + k + 1)
          (a₁ + 1) (a₁ + k) h3 (by simp) (by simp) (by simp) (by omega)
        exact percolate_Ico_adj (by omega) h4 (a₁ + 1) (a₁ + k) (by omega) (by omega) (by omega)
          (by simp) (by rw [show a₁ + 1 - 1 = a₁ by omega]; simp) (by simp)
          (by rw [show a₁ + 1 - 1 = a₁ by omega]; simp)
    · by_cases ha1ge : a₂ + 2 ≤ a₁
      · -- Case 3.2.1: a₃ > k, a₁ < k, a₂ < k - 1, a₁ ≥ a₂ + 2
        exact canon_percolate_l1_l2_pos hk hle hp12 hp13 hp23
          (l₁ := (a₁ - a₂) / 2) (l₂ := k - (a₂ + a₁ + 1) / 2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases ha1le : a₁ ≤ a₂
        · -- Case 3.2.2: a₃ > k, a₁ < k, a₂ < k - 1, a₁ ≤ a₂
          exact canon_percolate_l1_zero hk hle hp12 hp13 hp23 (l₂ := k - a₂)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · -- a₁ = a₂ + 1
          by_cases ha2lt : 3 * a₂ < k
          · -- Case 3.2.4: a₁ = a₂ + 1, 3 * a₂ < k
            exact canon_percolate_l1_zero hk hle hp12 hp13 hp23 (l₂ := k - a₁)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hsum : a₂ + a₃ ≤ 2 * k - 2
            · -- Case 3.2.3 (a₂ + a₃ ≤ 2k - 2)
              exact canon_percolate_l1_l2_pos hk hle hp12 hp13 hp23
                (l₁ := k - (a₂ + a₃ + 1) / 2) (l₂ := (a₃ - a₂) / 2)
                (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)
            · by_cases ha2small : a₂ ≤ k - 3
              · -- Case 3.2.3 (a₂ ≤ k - 3, a₂ + a₃ = 2k - 1) via Case 3.2.4 formula
                exact canon_percolate_l1_zero hk hle hp12 hp13 hp23 (l₂ := k - a₁)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              · -- Case 3.2.3b: (a₁, a₂, a₃) = (k - 1, k - 2, k + 1)
                have h1 := ico_step 0 0 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃) (k - 1) (2 * k - 2) hS0
                  (by simp) (by simp) (by simp) (by omega)
                have h2 := ico_step 0 0 a₁ (a₁ + a₂ + a₃) (k - 1) (2 * k - 2) (k - 1) (2 * k - 1) h1
                  (by simp) (by simp) (by simp) (by omega)
                have h3 := ico_step 0 (a₁ + a₂) a₁ (a₁ + a₂ + a₃)
                  (k - 1) (2 * k - 2) (k - 2) (2 * k - 1) h2
                  (by simp) (by simp) (by simp) (by omega)
                have h4 := ico_step (k - 1) (2 * k - 2) (k - 1) (2 * k - 1)
                  (k - 2) (2 * k - 1) (k - 2) (2 * k - 2) h3
                  (by simp) (by simp) (by simp) (by omega)
                exact percolate_Ico_adj (by omega) h4 (k - 1) (2 * k - 2)
                  (by omega) (by omega) (by omega) (by simp)
                  (by rw [show k - 1 - 1 = k - 2 by omega]; simp)
                  (by rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega]; simp)
                  (by rw [show k - 1 - 1 = k - 2 by omega,
                        show 2 * k - 2 + 1 = 2 * k - 1 by omega]; simp)

private theorem canon_percolate_ge_three {n k a₁ a₂ a₃ : ℕ}
    (hk : 3 ≤ k) (hle : a₁ + a₂ + a₃ ≤ n) (ha13 : a₁ ≤ a₃)
    (hp12 : 0 < a₁ + a₂) (hp13 : 0 < a₂ + a₃) (hp23 : 0 < a₁ + a₃)
    (hd12 : a₁ + a₂ ≤ 2 * k) (hd13 : a₂ + a₃ ≤ 2 * k) (hd23 : a₁ + a₃ ≤ 2 * k) :
    (qnkGraph n k).IsNeighborPercolating 3
      {zeroVec n, intervalVec n 0 (a₁ + a₂), intervalVec n a₁ (a₁ + a₂ + a₃)} := by
  rcases lt_trichotomy a₂ k with ha2lt | ha2eq | ha2gt
  · by_cases ha13le : a₁ + a₃ ≤ k
    · exact canon_percolate_case31 hk hle ha13 hp12 hp13 hp23 ha2lt ha13le
    · exact canon_percolate_case32 hk hle ha13 hp12 hp13 hp23 hd12 hd13 hd23 ha2lt
        (Nat.lt_of_not_ge ha13le)
  · exact canon_percolate_case2 hk hle ha13 hp12 hp13 hp23 hd12 hd13 hd23 ha2eq
  · exact canon_percolate_case1 hk hle ha13 hp12 hp13 hp23 hd12 hd13 hd23 ha2gt

/-- Exact combinatorial characterization of $3$-neighbor bootstrap percolation on $Q_{n,k}$
($n \ge 2$, $k \ge 3$): an initial set $\mathcal{A}_0$ percolates if and only if it contains three
distinct vertices with pairwise Hamming distances at most $2k$. -/
theorem isNeighborPercolating_three_iff {n k : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {A₀ : Finset (Fin n → Bool)} :
    (qnkGraph n k).IsNeighborPercolating 3 A₀ ↔
      ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀,
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        hammingDist x₁ x₂ ≤ 2 * k ∧ hammingDist x₁ x₃ ≤ 2 * k ∧ hammingDist x₂ x₃ ≤ 2 * k := by
  constructor
  · exact exists_good_triple_of_isNeighborPercolating (by omega) hn
  · rintro ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23, hd12, hd13, hd23⟩
    obtain ⟨φ, a₁, a₂, a₃, hlen, ha13, hp12, hp13, hp23, hq12, hq13, hq23, hsub⟩ :=
      exists_shift_perm_canon (k := k) hx₁ hx₂ hx₃ h12 h13 h23 hd12 hd13 hd23
    refine (SimpleGraph.Iso.isNeighborPercolating_iff φ).mp ?_
    exact SimpleGraph.IsNeighborPercolating.mono
      (canon_percolate_ge_three hk hlen ha13 hp12 hp13 hp23 hq12 hq13 hq23) hsub

end Papers.arxiv_2412_20982
