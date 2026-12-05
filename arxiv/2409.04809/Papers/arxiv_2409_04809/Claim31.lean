module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04809.GraphDifferences

import Papers.arxiv_2409_04809.Defs

/-!
# Claim 3.1: Short-Sum Rigidity for Difference Sets on Power Vertex Sets

Formalization of Claim 3.1 (`\label{clm:31}`, lines 882–970) of Reiher–Rödl–Schacht
(`arXiv:2409.04809`):

For an integer $k \ge 2$, any $\ell \in \mathbb{N}$, a graph $G$ on
$V_{2k+1} = \{(2k+1)^n : n \in \mathbb{N}\}$ in which every chordless cycle of length at most $2k$
has length $2k$ and has its edges contained in a unique ordered induced copy of $\Theta_{k,\ell}$,
and integers $s, t \ge 1$ with $s + t \le 2k$, any equality
$x_1 + \dots + x_s = y_1 + \dots + y_t$ of monotone tuples in `diffSetOfGraph G` either yields
$s = t$ and $x = y$, or forces $s = t = k$ and arises from two distinct ascending branches of a
unique ordered induced copy of $\Theta_{k,\ell}$ in $G$ with all $2k$ terms distinct.

## Main declarations

* `claim_3_1`.

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Section 3 (`\label{clm:31}`, lines 882–970): `claim_3_1`.
-/

public section

namespace Papers.arxiv_2409_04809

open Finset SimpleGraph

private lemma claim_3_1_disjoint {k l : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (powSet (2 * k + 1))}
    (hcyc : HasUniqueShortCycleThetaCopy G k l (2 * k))
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s + t ≤ 2 * k)
    {x : Fin s → ℕ} {y : Fin t → ℕ}
    (hx_mem : ∀ i, x i ∈ diffSetOfGraph G) (hy_mem : ∀ j, y j ∈ diffSetOfGraph G)
    (hx_mono : Monotone x) (hy_mono : Monotone y)
    (hsum : ∑ i, x i = ∑ j, y j)
    (hdisj_val : ∀ (i : Fin s) (j : Fin t), x i ≠ y j) :
    ∃ (hsk : s = k) (htk : t = k),
      (∃! p : OrderedEmbedding (thetaGraph k l) G × Fin l × Fin l,
        p.2.1 ≠ p.2.2 ∧
        (∀ i : Fin k,
          x ⟨i.val, hsk ▸ i.isLt⟩ =
            (p.1 (thetaPathVertex k l hk p.2.1 i.succ) : ℕ) -
              (p.1 (thetaPathVertex k l hk p.2.1 i.castSucc) : ℕ)) ∧
        (∀ i : Fin k,
          y ⟨i.val, htk ▸ i.isLt⟩ =
            (p.1 (thetaPathVertex k l hk p.2.2 i.succ) : ℕ) -
              (p.1 (thetaPathVertex k l hk p.2.2 i.castSucc) : ℕ))) ∧
      Function.Injective (Sum.elim x y) := by
  classical
  let m := 2 * k + 1
  have hm : 2 ≤ m := by omega
  let xd : Fin s → diffSetOfGraph G := fun i ↦ ⟨x i, hx_mem i⟩
  let yd : Fin t → diffSetOfGraph G := fun j ↦ ⟨y j, hy_mem j⟩
  let f : ℕ → ℤ := fun n ↦
    (#{i : Fin s | hiExp hm (xd i) = n} : ℤ) - (#{i : Fin s | loExp hm (xd i) = n} : ℤ)
  let g : ℕ → ℤ := fun n ↦
    (#{j : Fin t | hiExp hm (yd j) = n} : ℤ) - (#{j : Fin t | loExp hm (yd j) = n} : ℤ)
  let S : Finset ℕ :=
    (Finset.univ.image fun i : Fin s ↦ hiExp hm (xd i)) ∪
    (Finset.univ.image fun i : Fin s ↦ loExp hm (xd i)) ∪
    (Finset.univ.image fun j : Fin t ↦ hiExp hm (yd j)) ∪
    (Finset.univ.image fun j : Fin t ↦ loExp hm (yd j))
  have hf_sum : ∑ n ∈ S, f n * (m : ℤ) ^ n = ∑ i : Fin s, (x i : ℤ) := by
    have h1 : ∑ n ∈ S, (#{i : Fin s | hiExp hm (xd i) = n} : ℤ) * (m : ℤ) ^ n =
        ∑ i : Fin s, (m : ℤ) ^ (hiExp hm (xd i)) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : hiExp hm (xd i) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      rw [Finset.sum_eq_single (hiExp hm (xd i))
        (fun n _ hne ↦ by simp [hne.symm]) (fun hnot ↦ (hnot hmem).elim)]
      simp
    have h2 : ∑ n ∈ S, (#{i : Fin s | loExp hm (xd i) = n} : ℤ) * (m : ℤ) ^ n =
        ∑ i : Fin s, (m : ℤ) ^ (loExp hm (xd i)) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : loExp hm (xd i) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      rw [Finset.sum_eq_single (loExp hm (xd i))
        (fun n _ hne ↦ by simp [hne.symm]) (fun hnot ↦ (hnot hmem).elim)]
      simp
    simp only [f, sub_mul, Finset.sum_sub_distrib, h1, h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (diff_int_eq_pow_sub_pow hm (xd i)).symm
  have hg_sum : ∑ n ∈ S, g n * (m : ℤ) ^ n = ∑ j : Fin t, (y j : ℤ) := by
    have h1 : ∑ n ∈ S, (#{j : Fin t | hiExp hm (yd j) = n} : ℤ) * (m : ℤ) ^ n =
        ∑ j : Fin t, (m : ℤ) ^ (hiExp hm (yd j)) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : hiExp hm (yd j) ∈ S :=
        Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      rw [Finset.sum_eq_single (hiExp hm (yd j))
        (fun n _ hne ↦ by simp [hne.symm]) (fun hnot ↦ (hnot hmem).elim)]
      simp
    have h2 : ∑ n ∈ S, (#{j : Fin t | loExp hm (yd j) = n} : ℤ) * (m : ℤ) ^ n =
        ∑ j : Fin t, (m : ℤ) ^ (loExp hm (yd j)) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : loExp hm (yd j) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [Finset.sum_eq_single (loExp hm (yd j))
        (fun n _ hne ↦ by simp [hne.symm]) (fun hnot ↦ (hnot hmem).elim)]
      simp
    simp only [g, sub_mul, Finset.sum_sub_distrib, h1, h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (diff_int_eq_pow_sub_pow hm (yd j)).symm
  have hfg : ∀ n : ℕ, f n = g n := by
    have hbound : ∀ n ∈ S, |f n - g n| < (m : ℤ) := fun n _ ↦ by
      have hf1 : (#{i : Fin s | hiExp hm (xd i) = n} : ℤ) ≤ s := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun i ↦ hiExp hm (xd i) = n)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
      have hf2 : (#{i : Fin s | loExp hm (xd i) = n} : ℤ) ≤ s := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun i ↦ loExp hm (xd i) = n)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
      have hg1 : (#{j : Fin t | hiExp hm (yd j) = n} : ℤ) ≤ t := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun j ↦ hiExp hm (yd j) = n)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
      have hg2 : (#{j : Fin t | loExp hm (yd j) = n} : ℤ) ≤ t := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun j ↦ loExp hm (yd j) = n)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
      have hfn : |f n| ≤ s := abs_le.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
      have hgn : |g n| ≤ t := abs_le.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
      have htri := abs_sub (f n) (g n)
      have hm_cast : ((2 * k + 1 : ℕ) : ℤ) = (m : ℤ) := rfl
      omega
    have hzero : ∑ n ∈ S, (f n - g n) * (m : ℤ) ^ n = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, hf_sum, hg_sum]
      have hcast : ((∑ i : Fin s, x i : ℕ) : ℤ) = ((∑ j : Fin t, y j : ℕ) : ℤ) :=
        congrArg Nat.cast hsum
      push_cast at hcast
      omega
    have hS := int_eq_zero_of_sum_finset_mul_pow_eq_zero hm hbound hzero
    intro n
    by_cases hn : n ∈ S
    · exact sub_eq_zero.mp (hS n hn)
    · have h1 : #{i : Fin s | hiExp hm (xd i) = n} = 0 := Finset.card_eq_zero.mpr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro rfl; exact hn (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
      have h2 : #{i : Fin s | loExp hm (xd i) = n} = 0 := Finset.card_eq_zero.mpr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro rfl; exact hn (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
      have h3 : #{j : Fin t | hiExp hm (yd j) = n} = 0 := Finset.card_eq_zero.mpr (by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro rfl; exact hn (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      have h4 : #{j : Fin t | loExp hm (yd j) = n} = 0 := Finset.card_eq_zero.mpr (by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro rfl
        exact hn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      simp [f, g, h1, h2, h3, h4]
  let ex : Fin s → Sym2 (powSet m) := fun i ↦ s(loVert (xd i), hiVert (xd i))
  let ey : Fin t → Sym2 (powSet m) := fun j ↦ s(loVert (yd j), hiVert (yd j))
  let Ex : Finset (Sym2 (powSet m)) := Finset.univ.image ex
  let Ey : Finset (Sym2 (powSet m)) := Finset.univ.image ey
  let EM : Finset (Sym2 (powSet m)) := Ex ∪ Ey
  have hdisj_E : Disjoint Ex Ey := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp he2
    have hxd_yd : xd i = yd j := (edge_eq_iff_diff_eq (xd i) (yd j)).mp heq.symm
    exact hdisj_val i j (congrArg Subtype.val hxd_yd)
  have hEM_edge : ∀ e ∈ EM, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1; exact adj_loVert_hiVert (xd i)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he2; exact adj_loVert_hiVert (yd j)
  let M : G.Subgraph :=
    { verts := { v : powSet m | ∃ e ∈ EM, v ∈ e }
      Adj := fun u v ↦ s(u, v) ∈ EM
      adj_sub := fun {u v} h ↦ hEM_edge s(u, v) h
      edge_vert := fun h ↦ ⟨_, h, Sym2.mem_mk_left _ _⟩
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hM_edgeSet : M.edgeSet = (EM : Set (Sym2 (powSet m))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v => rfl
  have hM_fin : M.verts.Finite :=
    ((EM.biUnion Sym2.toFinset).finite_toSet).subset fun v ⟨e, he, hv⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩)
  have hM_ne : M.verts.Nonempty := by
    let i₀ : Fin s := ⟨0, by omega⟩
    exact ⟨loVert (xd i₀), ex i₀,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)),
      Sym2.mem_mk_left _ _⟩
  have hM_deg : ∀ v ∈ M.verts, ∃ w₁ w₂ : powSet m, w₁ ≠ w₂ ∧ M.Adj v w₁ ∧ M.Adj v w₂ := by
    intro v ⟨e₀, he₀_EM, hv_e₀⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hex_nb : ∃ w : powSet m, M.Adj v w := by
        rcases Sym2.mem_iff.mp hv_e₀ with rfl | rfl
        · exact ⟨b, he₀_EM⟩
        · exact ⟨a, by simpa [M, Sym2.eq_swap] using he₀_EM⟩
      obtain ⟨w₀, hw₀⟩ := hex_nb
      by_contra hno2
      push Not at hno2
      have huniq_edge : ∀ e ∈ EM, v ∈ e → e = s(v, w₀) := by
        intro e he hve
        induction e using Sym2.ind with
        | _ u₁ u₂ =>
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · have hu₂ : u₂ = w₀ := by
              by_contra hne
              exact hno2 u₂ w₀ hne he hw₀
            rw [hu₂]
          · have hu₁ : u₁ = w₀ := by
              by_contra hne
              exact hno2 u₁ w₀ hne (by simpa [M, Sym2.eq_swap] using he) hw₀
            rw [hu₁, Sym2.eq_swap]
      let n := expOfPow hm v
      have hvw₀_ne : v ≠ w₀ := (hEM_edge s(v, w₀) hw₀).ne
      have hcase_order : (w₀ : ℕ) < (v : ℕ) ∨ (v : ℕ) < (w₀ : ℕ) :=
        lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hvw₀_ne.symm)
      rcases Finset.mem_union.mp hw₀ with hEx | hEy
      · have hnot_Ey : s(v, w₀) ∉ Ey := Finset.disjoint_left.mp hdisj_E hEx
        have hg_zero : g n = 0 := by
          have hg1 : #{j : Fin t | hiExp hm (yd j) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hhi
            have hv_eq : hiVert (yd j) = v := expOfPow_injective hm hhi
            have he_mem : ey j ∈ EM :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have he_eq := huniq_edge (ey j) he_mem (by simp [ey, hv_eq])
            exact hnot_Ey (he_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          have hg2 : #{j : Fin t | loExp hm (yd j) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hlo
            have hv_eq : loVert (yd j) = v := expOfPow_injective hm hlo
            have he_mem : ey j ∈ EM :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have he_eq := huniq_edge (ey j) he_mem (by simp [ey, hv_eq])
            exact hnot_Ey (he_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          simp [g, hg1, hg2]
        obtain ⟨i₀, _, hi₀_eq⟩ := Finset.mem_image.mp hEx
        rcases hcase_order with hlt | hgt
        · have hf2 : #{i : Fin s | loExp hm (xd i) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hlo
            have hv_eq : loVert (xd i) = v := expOfPow_injective hm hlo
            have he_mem : ex i ∈ EM :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            have he_eq := huniq_edge (ex i) he_mem (by simp [ex, hv_eq])
            have hlt_i := loVert_lt_hiVert (xd i)
            rw [hv_eq] at hlt_i
            rcases Sym2.eq_iff.mp he_eq with ⟨_, hB⟩ | ⟨_, hB⟩
            · rw [hB] at hlt_i; exact lt_asymm hlt hlt_i
            · rw [hB] at hlt_i; exact lt_irrefl _ hlt_i)
          have hi₀_hi : hiExp hm (xd i₀) = n := by
            have hlt_i := loVert_lt_hiVert (xd i₀)
            rcases Sym2.eq_iff.mp hi₀_eq with ⟨hA, hB⟩ | ⟨_, hB⟩
            · rw [hA, hB] at hlt_i; omega
            · exact congrArg (expOfPow hm) hB
          have hf1 : 1 ≤ #{i : Fin s | hiExp hm (xd i) = n} :=
            Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_hi⟩⟩
          have hf_pos : 0 < f n := by dsimp [f]; omega
          rw [hfg n, hg_zero] at hf_pos; omega
        · have hf1 : #{i : Fin s | hiExp hm (xd i) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hhi
            have hv_eq : hiVert (xd i) = v := expOfPow_injective hm hhi
            have he_mem : ex i ∈ EM :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            have he_eq := huniq_edge (ex i) he_mem (by simp [ex, hv_eq])
            have hlt_i := loVert_lt_hiVert (xd i)
            rw [hv_eq] at hlt_i
            rcases Sym2.eq_iff.mp he_eq with ⟨hA, _⟩ | ⟨hA, _⟩
            · rw [hA] at hlt_i; exact lt_irrefl _ hlt_i
            · rw [hA] at hlt_i; exact lt_asymm hgt hlt_i)
          have hi₀_lo : loExp hm (xd i₀) = n := by
            have hlt_i := loVert_lt_hiVert (xd i₀)
            rcases Sym2.eq_iff.mp hi₀_eq with ⟨hA, _⟩ | ⟨hA, hB⟩
            · exact congrArg (expOfPow hm) hA
            · rw [hA, hB] at hlt_i; omega
          have hf2 : 1 ≤ #{i : Fin s | loExp hm (xd i) = n} :=
            Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lo⟩⟩
          have hf_neg : f n < 0 := by dsimp [f]; omega
          rw [hfg n, hg_zero] at hf_neg; omega
      · have hnot_Ex : s(v, w₀) ∉ Ex := Finset.disjoint_right.mp hdisj_E hEy
        have hf_zero : f n = 0 := by
          have hf1 : #{i : Fin s | hiExp hm (xd i) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hhi
            have hv_eq : hiVert (xd i) = v := expOfPow_injective hm hhi
            have he_mem : ex i ∈ EM :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            have he_eq := huniq_edge (ex i) he_mem (by simp [ex, hv_eq])
            exact hnot_Ex (he_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          have hf2 : #{i : Fin s | loExp hm (xd i) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hlo
            have hv_eq : loVert (xd i) = v := expOfPow_injective hm hlo
            have he_mem : ex i ∈ EM :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            have he_eq := huniq_edge (ex i) he_mem (by simp [ex, hv_eq])
            exact hnot_Ex (he_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          simp [f, hf1, hf2]
        obtain ⟨j₀, _, hj₀_eq⟩ := Finset.mem_image.mp hEy
        rcases hcase_order with hlt | hgt
        · have hg2 : #{j : Fin t | loExp hm (yd j) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hlo
            have hv_eq : loVert (yd j) = v := expOfPow_injective hm hlo
            have he_mem : ey j ∈ EM :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have he_eq := huniq_edge (ey j) he_mem (by simp [ey, hv_eq])
            have hlt_j := loVert_lt_hiVert (yd j)
            rw [hv_eq] at hlt_j
            rcases Sym2.eq_iff.mp he_eq with ⟨_, hB⟩ | ⟨_, hB⟩
            · rw [hB] at hlt_j; exact lt_asymm hlt hlt_j
            · rw [hB] at hlt_j; exact lt_irrefl _ hlt_j)
          have hj₀_hi : hiExp hm (yd j₀) = n := by
            have hlt_j := loVert_lt_hiVert (yd j₀)
            rcases Sym2.eq_iff.mp hj₀_eq with ⟨hA, hB⟩ | ⟨_, hB⟩
            · rw [hA, hB] at hlt_j; omega
            · exact congrArg (expOfPow hm) hB
          have hg1 : 1 ≤ #{j : Fin t | hiExp hm (yd j) = n} :=
            Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_hi⟩⟩
          have hg_pos : 0 < g n := by dsimp [g]; omega
          rw [← hfg n, hf_zero] at hg_pos; omega
        · have hg1 : #{j : Fin t | hiExp hm (yd j) = n} = 0 := Finset.card_eq_zero.mpr (by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hhi
            have hv_eq : hiVert (yd j) = v := expOfPow_injective hm hhi
            have he_mem : ey j ∈ EM :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have he_eq := huniq_edge (ey j) he_mem (by simp [ey, hv_eq])
            have hlt_j := loVert_lt_hiVert (yd j)
            rw [hv_eq] at hlt_j
            rcases Sym2.eq_iff.mp he_eq with ⟨hA, _⟩ | ⟨hA, _⟩
            · rw [hA] at hlt_j; exact lt_irrefl _ hlt_j
            · rw [hA] at hlt_j; exact lt_asymm hgt hlt_j)
          have hj₀_lo : loExp hm (yd j₀) = n := by
            have hlt_j := loVert_lt_hiVert (yd j₀)
            rcases Sym2.eq_iff.mp hj₀_eq with ⟨hA, _⟩ | ⟨hA, hB⟩
            · exact congrArg (expOfPow hm) hA
            · rw [hA, hB] at hlt_j; omega
          have hg2 : 1 ≤ #{j : Fin t | loExp hm (yd j) = n} :=
            Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_lo⟩⟩
          have hg_neg : g n < 0 := by dsimp [g]; omega
          rw [← hfg n, hf_zero] at hg_neg; omega
  obtain ⟨u₀, C, hC_cyc, hC_edges⟩ := exists_cycle_of_minDegree_two M hM_fin hM_ne hM_deg
  have hC_sub : C.edges.toFinset ⊆ EM := fun e he ↦
    Finset.mem_coe.mp (hM_edgeSet ▸ hC_edges e (List.mem_toFinset.mp he))
  have hC_ge : 2 * k ≤ C.length := hcyc.girth_ge le_rfl C hC_cyc
  have hC_card : C.edges.toFinset.card = C.length := by
    rw [List.toFinset_card_of_nodup hC_cyc.edges_nodup, Walk.length_edges]
  have hEx_le : Ex.card ≤ s :=
    (Finset.card_image_le).trans (by simp)
  have hEy_le : Ey.card ≤ t :=
    (Finset.card_image_le).trans (by simp)
  have hEM_le : EM.card ≤ Ex.card + Ey.card := Finset.card_union_le Ex Ey
  have hC_le : C.length ≤ EM.card := by
    rw [← hC_card]; exact Finset.card_le_card hC_sub
  have hC_len : C.length = 2 * k := by omega
  have hEM_eq : C.edges.toFinset = EM :=
    Finset.eq_of_subset_of_card_le hC_sub (by rw [hC_card, hC_len]; omega)
  have hEx_card : Ex.card = s := by omega
  have hEy_card : Ey.card = t := by omega
  have hst_eq_2k : s + t = 2 * k := by omega
  have hex_inj : Function.Injective ex := fun a b hab ↦
    Finset.card_image_iff.mp (by rw [Finset.card_univ, Fintype.card_fin]; exact hEx_card)
      (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hey_inj : Function.Injective ey := fun a b hab ↦
    Finset.card_image_iff.mp (by rw [Finset.card_univ, Fintype.card_fin]; exact hEy_card)
      (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hC_ind : C.IsChordless := isChordless_of_cycle_length_eq_two_mul hcyc hC_cyc hC_len
  obtain ⟨_, K₀, ⟨hK₀_ord, hK₀_edges⟩, hK₀_uniq⟩ := hcyc C hC_cyc hC_ind (by omega)
  rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp
    (mem_orderedInducedCopies.mp hK₀_ord) with ⟨f₀, rfl⟩
  have hu₀_in : u₀ ∈ Set.range f₀ := by
    cases hC_def : C with
    | nil => exact absurd hC_def hC_cyc.ne_nil
    | @cons _ v _ hadj q =>
      exact f₀.toSubgraph.edge_vert (hK₀_edges s(u₀, v) (by simp [hC_def]))
  obtain ⟨w₀, w₁, C', hu₀', hu₁', hC'_map⟩ := liftWalkToOrderedEmbedding f₀ C hK₀_edges hu₀_in
  have hw_eq : w₀ = w₁ := f₀.injective (hu₀'.trans hu₁'.symm)
  subst hw_eq
  have hC'_eq : C'.map f₀.toRelHom = C.copy hu₀'.symm hu₁'.symm := by
    rw [← hC'_map, Walk.copy_copy, Walk.copy_rfl_rfl]
  have hC'_cyc : C'.IsCycle := by
    have hwc : (C.copy hu₀'.symm hu₁'.symm).IsCycle := (Walk.isCycle_copy _ _).mpr hC_cyc
    rw [← hC'_eq] at hwc
    exact hwc.of_map
  obtain ⟨j₁, j₂, hj₁₂, hC'_paths⟩ := thetaGraph_cycle_paths hk hC'_cyc
  let mapEdge : Sym2 (ThetaVert k l) → Sym2 (powSet m) := Sym2.map f₀
  have hmapEdge_inj : Function.Injective mapEdge := Sym2.map.injective f₀.injective
  let B : Fin l → Finset (Sym2 (powSet m)) := fun j ↦ (thetaPathEdges k l hk j).image mapEdge
  have hEM_B : EM = B j₁ ∪ B j₂ := by
    have hmap_toFinset : (Walk.map f₀.toRelHom C').edges.toFinset =
        C'.edges.toFinset.image mapEdge := by
      ext e; simp [mapEdge, Walk.edges_map]
    rw [← hEM_eq, ← Walk.edges_copy C hu₀'.symm hu₁'.symm, ← hC'_eq, hmap_toFinset,
      hC'_paths, Finset.image_union]
  have hB_mem : ∀ (j : Fin l) (i : Fin k),
      s(f₀ (thetaPathVertex k l hk j i.castSucc), f₀ (thetaPathVertex k l hk j i.succ)) ∈ B j := by
    intro j i
    refine Finset.mem_image.mpr ⟨thetaPathEdge k l hk j i, ?_, ?_⟩
    · rw [thetaPathEdges_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rw [thetaPathEdge_eq]; rfl
  have hB_disj : Disjoint (B j₁) (B j₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨e1, he1', rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨e2, he2', heq⟩ := Finset.mem_image.mp he2
    have he12 : e1 = e2 := hmapEdge_inj heq.symm
    subst he12
    rw [thetaPathEdges_eq] at he1' he2'
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp he1'
    obtain ⟨i2, _, heq'⟩ := Finset.mem_image.mp he2'
    rw [thetaPathEdge_eq, thetaPathEdge_eq] at heq'
    have h1 := strictMono_thetaPathVertex k l hk j₁ i1.castSucc_lt_succ
    have h2 := strictMono_thetaPathVertex k l hk j₂ i2.castSucc_lt_succ
    rcases Sym2.eq_iff.mp heq' with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · by_cases hi0 : i1.val = 0
      · rw [thetaPathVertex_mid hk j₁ (by simp) (by simp [hi0]; omega)] at hB
        have hpos2 : 0 < i2.succ.val := by simp
        have hlt2 : i2.succ.val < k := by
          by_contra hge
          have hge' : k ≤ i2.succ.val := Nat.le_of_not_lt hge
          have hlt_k1 : i2.succ.val < k + 1 := i2.succ.isLt
          have hlast2 : i2.succ = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hlast2, thetaPathVertex_last] at hB
          cases hB
        rw [thetaPathVertex_mid hk j₂ hpos2 hlt2] at hB
        exact hj₁₂ (ThetaVert.mid.inj hB).1.symm
      · rw [thetaPathVertex_mid hk j₁ (by simp; omega) (by dsimp; omega)] at hA
        have hpos2 : 0 < i2.castSucc.val := by
          by_contra h0
          have hz2 : i2.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
          rw [hz2, thetaPathVertex_zero] at hA
          cases hA
        have hlt2 : i2.castSucc.val < k := by dsimp; omega
        rw [thetaPathVertex_mid hk j₂ hpos2 hlt2] at hA
        exact hj₁₂ (ThetaVert.mid.inj hA).1.symm
    · rw [← hB, ← hA] at h1; exact lt_asymm h1 h2
  have hB_card : ∀ j : Fin l, (B j).card = k := by
    intro j
    rw [Finset.card_image_of_injective _ hmapEdge_inj, thetaPathEdges_eq,
      Finset.card_image_of_injective _ fun i₁ i₂ h ↦ by
        rw [thetaPathEdge_eq, thetaPathEdge_eq] at h
        have h1 := strictMono_thetaPathVertex k l hk j i₁.castSucc_lt_succ
        have h2 := strictMono_thetaPathVertex k l hk j i₂.castSucc_lt_succ
        rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, hB⟩
        · exact Fin.castSucc_inj.mp (thetaPathVertex_injective k l hk j hA)
        · rw [hA, hB] at h1; exact (lt_asymm h1 h2).elim,
      Finset.card_univ, Fintype.card_fin]
  have h_branch_pure : ∀ (j : Fin l), (j = j₁ ∨ j = j₂) →
      B j ⊆ Ex ∨ B j ⊆ Ey := by
    intro j hj_mem
    let edgeAt : Fin k → Sym2 (powSet m) := fun i ↦
      s(f₀ (thetaPathVertex k l hk j i.castSucc), f₀ (thetaPathVertex k l hk j i.succ))
    have h_step : ∀ (r : ℕ) (hr : r + 1 < k),
        edgeAt ⟨r, by omega⟩ ∈ Ex ↔ edgeAt ⟨r + 1, hr⟩ ∈ Ex := by
      intro r hr
      let v := f₀ (thetaPathVertex k l hk j ⟨r + 1, by omega⟩)
      let n := expOfPow hm v
      let e_prev := edgeAt ⟨r, by omega⟩
      let e_next := edgeAt ⟨r + 1, hr⟩
      have he_prev_mem : e_prev ∈ EM := by
        rw [hEM_B]
        rcases hj_mem with hj1 | hj2
        · subst hj1; exact Finset.mem_union_left _ (hB_mem j ⟨r, by omega⟩)
        · subst hj2; exact Finset.mem_union_right _ (hB_mem j ⟨r, by omega⟩)
      have he_next_mem : e_next ∈ EM := by
        rw [hEM_B]
        rcases hj_mem with hj1 | hj2
        · subst hj1; exact Finset.mem_union_left _ (hB_mem j ⟨r + 1, hr⟩)
        · subst hj2; exact Finset.mem_union_right _ (hB_mem j ⟨r + 1, hr⟩)
      have hv_mid : thetaPathVertex k l hk j ⟨r + 1, by omega⟩ =
          .mid j ⟨r, by omega⟩ :=
        thetaPathVertex_succ_mid hk j ⟨r, by omega⟩
      have h_only_two : ∀ e ∈ EM, v ∈ e → e = e_prev ∨ e = e_next := by
        intro e he hve
        rw [hEM_B, Finset.mem_union] at he
        have hex_edge : ∃ (j' : Fin l) (i' : Fin k),
            e = s(f₀ (thetaPathVertex k l hk j' i'.castSucc),
              f₀ (thetaPathVertex k l hk j' i'.succ)) := by
          rcases he with heB | heB
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp heB
            rw [thetaPathEdges_eq] at he₀
            obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he₀
            rw [thetaPathEdge_eq]; exact ⟨j₁, i', rfl⟩
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp heB
            rw [thetaPathEdges_eq] at he₀
            obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he₀
            rw [thetaPathEdge_eq]; exact ⟨j₂, i', rfl⟩
        obtain ⟨j', i', rfl⟩ := hex_edge
        rcases Sym2.mem_iff.mp hve with hv1 | hv2
        · have hv1' := f₀.injective hv1
          rw [hv_mid] at hv1'
          have hi'_pos : 0 < i'.val := Nat.pos_of_ne_zero fun h0 ↦ by
            have : i'.castSucc = 0 := Fin.ext h0
            rw [this, thetaPathVertex_zero] at hv1'; cases hv1'
          rw [thetaPathVertex_mid hk j' (by dsimp; omega) (by dsimp; omega)] at hv1'
          obtain ⟨rfl, hi_eq⟩ := ThetaVert.mid.inj hv1'
          have hi_val : i'.val = r + 1 := by
            have := congrArg Fin.val hi_eq; dsimp at this; omega
          right; dsimp [e_next, edgeAt]; congr 3 <;> apply Fin.ext <;> dsimp <;> omega
        · have hv2' := f₀.injective hv2
          rw [hv_mid] at hv2'
          have hi'_lt : i'.val + 1 < k := lt_of_le_of_ne i'.isLt fun hlast ↦ by
            have : i'.succ = Fin.last k := Fin.ext (by dsimp; omega)
            rw [this, thetaPathVertex_last] at hv2'; cases hv2'
          rw [thetaPathVertex_mid hk j' (by dsimp; omega) (by dsimp; omega)] at hv2'
          obtain ⟨rfl, hi_eq⟩ := ThetaVert.mid.inj hv2'
          have hi_val : i'.val = r := by
            have := congrArg Fin.val hi_eq; dsimp at this; omega
          left; dsimp [e_prev, edgeAt]; congr 3 <;> apply Fin.ext <;> dsimp <;> omega
      have h_hi_x : ∀ i : Fin s, hiExp hm (xd i) = n ↔ ex i = e_prev := by
        intro i
        constructor
        · intro hhi
          have hv_eq : hiVert (xd i) = v := expOfPow_injective hm hhi
          have hmem : ex i ∈ EM :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rcases h_only_two (ex i) hmem (by simp [ex, hv_eq]) with h1 | h2
          · exact h1
          · exfalso
            have hlt_i := loVert_lt_hiVert (xd i)
            rw [hv_eq] at hlt_i
            dsimp [ex, e_next, edgeAt] at h2
            rcases Sym2.eq_iff.mp h2 with ⟨hA, _⟩ | ⟨hA, _⟩
            · rw [hA] at hlt_i; exact lt_irrefl _ hlt_i
            · rw [hA] at hlt_i
              exact lt_asymm (f₀.strictMono
                (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_i
        · intro hex_eq
          dsimp [ex, e_prev, edgeAt] at hex_eq
          have hlt_i := loVert_lt_hiVert (xd i)
          rcases Sym2.eq_iff.mp hex_eq with ⟨_, hB⟩ | ⟨hA, hB⟩
          · exact congrArg (expOfPow hm) hB
          · rw [hA, hB] at hlt_i
            exact False.elim (lt_asymm (f₀.strictMono
              (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_i)
      have h_lo_x : ∀ i : Fin s, loExp hm (xd i) = n ↔ ex i = e_next := by
        intro i
        constructor
        · intro hlo
          have hv_eq : loVert (xd i) = v := expOfPow_injective hm hlo
          have hmem : ex i ∈ EM :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rcases h_only_two (ex i) hmem (by simp [ex, hv_eq]) with h1 | h2
          · exfalso
            have hlt_i := loVert_lt_hiVert (xd i)
            rw [hv_eq] at hlt_i
            dsimp [ex, e_prev, edgeAt] at h1
            rcases Sym2.eq_iff.mp h1 with ⟨_, hB⟩ | ⟨_, hB⟩
            · rw [hB] at hlt_i; exact lt_irrefl _ hlt_i
            · rw [hB] at hlt_i
              exact lt_asymm (f₀.strictMono
                (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_i
          · exact h2
        · intro hex_eq
          dsimp [ex, e_next, edgeAt] at hex_eq
          have hlt_i := loVert_lt_hiVert (xd i)
          rcases Sym2.eq_iff.mp hex_eq with ⟨hA, _⟩ | ⟨hA, hB⟩
          · exact congrArg (expOfPow hm) hA
          · rw [hA, hB] at hlt_i
            exact False.elim (lt_asymm (f₀.strictMono
              (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_i)
      have h_hi_y : ∀ j' : Fin t, hiExp hm (yd j') = n ↔ ey j' = e_prev := by
        intro j'
        constructor
        · intro hhi
          have hv_eq : hiVert (yd j') = v := expOfPow_injective hm hhi
          have hmem : ey j' ∈ EM :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
          rcases h_only_two (ey j') hmem (by simp [ey, hv_eq]) with h1 | h2
          · exact h1
          · exfalso
            have hlt_j := loVert_lt_hiVert (yd j')
            rw [hv_eq] at hlt_j
            dsimp [ey, e_next, edgeAt] at h2
            rcases Sym2.eq_iff.mp h2 with ⟨hA, _⟩ | ⟨hA, _⟩
            · rw [hA] at hlt_j; exact lt_irrefl _ hlt_j
            · rw [hA] at hlt_j
              exact lt_asymm (f₀.strictMono
                (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_j
        · intro hey_eq
          dsimp [ey, e_prev, edgeAt] at hey_eq
          have hlt_j := loVert_lt_hiVert (yd j')
          rcases Sym2.eq_iff.mp hey_eq with ⟨_, hB⟩ | ⟨hA, hB⟩
          · exact congrArg (expOfPow hm) hB
          · rw [hA, hB] at hlt_j
            exact False.elim (lt_asymm (f₀.strictMono
              (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_j)
      have h_lo_y : ∀ j' : Fin t, loExp hm (yd j') = n ↔ ey j' = e_next := by
        intro j'
        constructor
        · intro hlo
          have hv_eq : loVert (yd j') = v := expOfPow_injective hm hlo
          have hmem : ey j' ∈ EM :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
          rcases h_only_two (ey j') hmem (by simp [ey, hv_eq]) with h1 | h2
          · exfalso
            have hlt_j := loVert_lt_hiVert (yd j')
            rw [hv_eq] at hlt_j
            dsimp [ey, e_prev, edgeAt] at h1
            rcases Sym2.eq_iff.mp h1 with ⟨_, hB⟩ | ⟨_, hB⟩
            · rw [hB] at hlt_j; exact lt_irrefl _ hlt_j
            · rw [hB] at hlt_j
              exact lt_asymm (f₀.strictMono
                (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_j
          · exact h2
        · intro hey_eq
          dsimp [ey, e_next, edgeAt] at hey_eq
          have hlt_j := loVert_lt_hiVert (yd j')
          rcases Sym2.eq_iff.mp hey_eq with ⟨hA, _⟩ | ⟨hA, hB⟩
          · exact congrArg (expOfPow hm) hA
          · rw [hA, hB] at hlt_j
            exact False.elim (lt_asymm (f₀.strictMono
              (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega)))) hlt_j)
      have hcard_hi_x : #{i : Fin s | hiExp hm (xd i) = n} = if e_prev ∈ Ex then 1 else 0 := by
        split_ifs with hp
        · obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hp
          have hset : Finset.univ.filter (fun i : Fin s ↦ hiExp hm (xd i) = n) = {i₀} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, h_hi_x]
            exact ⟨fun h ↦ hex_inj (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
          rw [hset, Finset.card_singleton]
        · rw [Finset.card_eq_zero]; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, h_hi_x]
          intro h; exact hp (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hcard_lo_x : #{i : Fin s | loExp hm (xd i) = n} = if e_next ∈ Ex then 1 else 0 := by
        split_ifs with hn
        · obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hn
          have hset : Finset.univ.filter (fun i : Fin s ↦ loExp hm (xd i) = n) = {i₀} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, h_lo_x]
            exact ⟨fun h ↦ hex_inj (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
          rw [hset, Finset.card_singleton]
        · rw [Finset.card_eq_zero]; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, h_lo_x]
          intro h; exact hn (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hcard_hi_y : #{j' : Fin t | hiExp hm (yd j') = n} = if e_prev ∈ Ey then 1 else 0 := by
        split_ifs with hp
        · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hp
          have hset : Finset.univ.filter (fun j' : Fin t ↦ hiExp hm (yd j') = n) = {j₀} := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, h_hi_y]
            exact ⟨fun h ↦ hey_inj (h.trans hj₀.symm), fun h ↦ h ▸ hj₀⟩
          rw [hset, Finset.card_singleton]
        · rw [Finset.card_eq_zero]; ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, h_hi_y]
          intro h; exact hp (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j'))
      have hcard_lo_y : #{j' : Fin t | loExp hm (yd j') = n} = if e_next ∈ Ey then 1 else 0 := by
        split_ifs with hn
        · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hn
          have hset : Finset.univ.filter (fun j' : Fin t ↦ loExp hm (yd j') = n) = {j₀} := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, h_lo_y]
            exact ⟨fun h ↦ hey_inj (h.trans hj₀.symm), fun h ↦ h ▸ hj₀⟩
          rw [hset, Finset.card_singleton]
        · rw [Finset.card_eq_zero]; ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, h_lo_y]
          intro h; exact hn (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j'))
      have h_eq := hfg n
      dsimp [f, g] at h_eq
      rw [hcard_hi_x, hcard_lo_x, hcard_hi_y, hcard_lo_y] at h_eq
      have hp_or : e_prev ∈ Ex ∨ e_prev ∈ Ey := Finset.mem_union.mp he_prev_mem
      have hn_or : e_next ∈ Ex ∨ e_next ∈ Ey := Finset.mem_union.mp he_next_mem
      have hp_not_both : ¬ (e_prev ∈ Ex ∧ e_prev ∈ Ey) := fun ⟨h1, h2⟩ ↦
        Finset.disjoint_left.mp hdisj_E h1 h2
      have hn_not_both : ¬ (e_next ∈ Ex ∧ e_next ∈ Ey) := fun ⟨h1, h2⟩ ↦
        Finset.disjoint_left.mp hdisj_E h1 h2
      have hp_ey : e_prev ∈ Ey ↔ e_prev ∉ Ex :=
        ⟨fun h2 h1 ↦ hp_not_both ⟨h1, h2⟩, hp_or.resolve_left⟩
      have hn_ey : e_next ∈ Ey ↔ e_next ∉ Ex :=
        ⟨fun h2 h1 ↦ hn_not_both ⟨h1, h2⟩, hn_or.resolve_left⟩
      change (e_prev ∈ Ex ↔ e_next ∈ Ex)
      by_cases hp_in : e_prev ∈ Ex <;> by_cases hn_in : e_next ∈ Ex <;>
        simp [hp_in, hn_in, hp_ey, hn_ey] at h_eq ⊢
    have h_all_same : ∀ (r : ℕ) (hr : r < k),
        edgeAt ⟨r, hr⟩ ∈ Ex ↔ edgeAt ⟨0, by omega⟩ ∈ Ex := by
      intro r
      induction r with
      | zero => intro _; exact Iff.rfl
      | succ r ih => intro hr; exact (h_step r hr).symm.trans (ih (by omega))
    by_cases h0 : edgeAt ⟨0, by omega⟩ ∈ Ex
    · left
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      rw [thetaPathEdges_eq] at he₀
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he₀
      rw [thetaPathEdge_eq]
      exact (h_all_same i.val i.isLt).mpr h0
    · right
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      rw [thetaPathEdges_eq] at he₀
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he₀
      rw [thetaPathEdge_eq]
      have he_mem : edgeAt i ∈ EM := by
        rw [hEM_B]
        rcases hj_mem with hj1 | hj2
        · subst hj1; exact Finset.mem_union_left _ (hB_mem j i)
        · subst hj2; exact Finset.mem_union_right _ (hB_mem j i)
      exact (Finset.mem_union.mp he_mem).resolve_left fun h1 ↦ h0 ((h_all_same i.val i.isLt).mp h1)
  have hEx_Ey_branches :
      ∃ (j j' : Fin l), j ≠ j' ∧ Ex = B j ∧ Ey = B j' := by
    rcases h_branch_pure j₁ (Or.inl rfl) with h1x | h1y <;>
      rcases h_branch_pure j₂ (Or.inr rfl) with h2x | h2y
    · exfalso
      have hsub : EM ⊆ Ex := by rw [hEM_B]; exact Finset.union_subset h1x h2x
      have hEy_sub : Ey ⊆ Ex := (Finset.subset_union_right).trans hsub
      have hEy_empty : Ey = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦
        Finset.disjoint_left.mp hdisj_E (hEy_sub he) he
      have : 0 < Ey.card := by rw [hEy_card]; omega
      simp [hEy_empty] at this
    · have hEx_eq : Ex = B j₁ := by
        refine Finset.Subset.antisymm (fun e he ↦ ?_) h1x
        have heM : e ∈ B j₁ ∪ B j₂ := hEM_B ▸ Finset.mem_union_left _ he
        rcases Finset.mem_union.mp heM with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisj_E he (h2y h)).elim
      have hEy_eq : Ey = B j₂ := by
        refine Finset.Subset.antisymm (fun e he ↦ ?_) h2y
        have heM : e ∈ B j₁ ∪ B j₂ := hEM_B ▸ Finset.mem_union_right _ he
        rcases Finset.mem_union.mp heM with h | h
        · exact (Finset.disjoint_left.mp hdisj_E (h1x h) he).elim
        · exact h
      exact ⟨j₁, j₂, hj₁₂, hEx_eq, hEy_eq⟩
    · have hEx_eq : Ex = B j₂ := by
        refine Finset.Subset.antisymm (fun e he ↦ ?_) h2x
        have heM : e ∈ B j₁ ∪ B j₂ := hEM_B ▸ Finset.mem_union_left _ he
        rcases Finset.mem_union.mp heM with h | h
        · exact (Finset.disjoint_left.mp hdisj_E he (h1y h)).elim
        · exact h
      have hEy_eq : Ey = B j₁ := by
        refine Finset.Subset.antisymm (fun e he ↦ ?_) h1y
        have heM : e ∈ B j₁ ∪ B j₂ := hEM_B ▸ Finset.mem_union_right _ he
        rcases Finset.mem_union.mp heM with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisj_E (h2x h) he).elim
      exact ⟨j₂, j₁, hj₁₂.symm, hEx_eq, hEy_eq⟩
    · exfalso
      have hsub : EM ⊆ Ey := by rw [hEM_B]; exact Finset.union_subset h1y h2y
      have hEx_sub : Ex ⊆ Ey := (Finset.subset_union_left).trans hsub
      have hEx_empty : Ex = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦
        Finset.disjoint_left.mp hdisj_E he (hEx_sub he)
      have : 0 < Ex.card := by rw [hEx_card]; omega
      simp [hEx_empty] at this
  obtain ⟨j, j', hjj', hEx_B, hEy_B⟩ := hEx_Ey_branches
  have hsk : s = k := by rw [← hEx_card, hEx_B, hB_card]
  have htk : t = k := by rw [← hEy_card, hEy_B, hB_card]
  have h_branch_formula : ∀ {r : ℕ} (hr : r = k) (z : Fin r → ℕ)
      (hz_mem : ∀ i, z i ∈ diffSetOfGraph G) (hz_mono : Monotone z)
      (hz_inj : Function.Injective fun i : Fin r ↦
        s(loVert ⟨z i, hz_mem i⟩, hiVert ⟨z i, hz_mem i⟩))
      (jb : Fin l)
      (hEz : (Finset.univ.image fun i : Fin r ↦
        s(loVert ⟨z i, hz_mem i⟩, hiVert ⟨z i, hz_mem i⟩)) = B jb),
      ∀ i : Fin k, z ⟨i.val, hr ▸ i.isLt⟩ =
        (f₀ (thetaPathVertex k l hk jb i.succ) : ℕ) -
          (f₀ (thetaPathVertex k l hk jb i.castSucc) : ℕ) := by
    intro r hr z hz_mem hz_mono hz_inj jb hEz
    let z' : Fin k → ℕ := fun i ↦ z ⟨i.val, hr ▸ i.isLt⟩
    let d_b : Fin k → ℕ := fun i ↦
      (f₀ (thetaPathVertex k l hk jb i.succ) : ℕ) -
        (f₀ (thetaPathVertex k l hk jb i.castSucc) : ℕ)
    have hz'_inj : Function.Injective z' := by
      intro i₁ i₂ heq
      have h1 : (⟨z ⟨i₁.val, hr ▸ i₁.isLt⟩, hz_mem _⟩ : diffSetOfGraph G) =
          ⟨z ⟨i₂.val, hr ▸ i₂.isLt⟩, hz_mem _⟩ := Subtype.ext heq
      have h2 := hz_inj ((edge_eq_iff_diff_eq _ _).mpr h1)
      exact Fin.ext (congrArg (Fin.val (n := r)) h2)
    have hz'_mono : Monotone z' := fun i₁ i₂ hle ↦ hz_mono (Fin.le_def.mpr hle)
    have hz'_smono : StrictMono z' := hz'_mono.strictMono_of_injective hz'_inj
    have hdb_step : ∀ (m₀ : ℕ) (hm₀ : m₀ + 1 < k),
        d_b ⟨m₀, by omega⟩ < d_b ⟨m₀ + 1, hm₀⟩ := by
      intro m₀ hm₀
      let i : Fin (k - 1) := ⟨m₀, by omega⟩
      let e0 := expOfPow hm (f₀ (thetaPathVertex k l hk jb ⟨m₀, by omega⟩))
      let e1 := expOfPow hm (f₀ (thetaPathVertex k l hk jb ⟨m₀ + 1, by omega⟩))
      let e2 := expOfPow hm (f₀ (thetaPathVertex k l hk jb ⟨m₀ + 2, by omega⟩))
      have he01 : e0 < e1 := (expOfPow_lt_iff hm).mpr (f₀.strictMono
        (strictMono_thetaPathVertex k l hk jb (Fin.mk_lt_mk.mpr (by omega))))
      have he12 : e1 < e2 := (expOfPow_lt_iff hm).mpr (f₀.strictMono
        (strictMono_thetaPathVertex k l hk jb (Fin.mk_lt_mk.mpr (by omega))))
      have hdiff01 : d_b ⟨m₀, by omega⟩ = m ^ e1 - m ^ e0 := by
        dsimp [d_b, e0, e1]; rw [pow_expOfPow hm, pow_expOfPow hm]
      have hdiff12 : d_b ⟨m₀ + 1, hm₀⟩ = m ^ e2 - m ^ e1 := by
        dsimp [d_b, e1, e2]; rw [pow_expOfPow hm, pow_expOfPow hm]
      rw [hdiff01, hdiff12]
      exact nat_pow_sub_pow_lt_pow_sub_pow hm he01 he12
    have hdb_smono : StrictMono d_b := by
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + 1 + d := ⟨b.val - (a.val + 1), by omega⟩
      induction d generalizing b with
      | zero =>
        have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact hdb_step a.val (by omega)
      | succ d ih =>
        have hlt_mid : a.val + 1 + d < k := by omega
        have h1 := ih (b := ⟨a.val + 1 + d, hlt_mid⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp)
        have h2 := hdb_step (a.val + 1 + d) (by omega)
        have hb : b = ⟨a.val + 1 + d + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact h1.trans h2
    have hrange : Set.range z' = Set.range d_b := by
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have he_mem : s(loVert ⟨z ⟨i.val, hr ▸ i.isLt⟩, hz_mem _⟩,
            hiVert ⟨z ⟨i.val, hr ▸ i.isLt⟩, hz_mem _⟩) ∈ B jb := by
          rw [← hEz]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp he_mem
        rw [thetaPathEdges_eq] at he₀
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he₀
        rw [thetaPathEdge_eq] at heq
        refine ⟨i', ?_⟩
        have hdiff := congrArg edgeDiff heq
        dsimp [mapEdge] at hdiff
        rw [edgeDiff_mk_of_lt (loVert_lt_hiVert _),
          ← hiVert_sub_loVert _, edgeDiff_mk_of_lt (f₀.strictMono
            (strictMono_thetaPathVertex k l hk jb i'.castSucc_lt_succ))] at hdiff
        exact hdiff
      · rintro ⟨i', rfl⟩
        have he_mem : s(f₀ (thetaPathVertex k l hk jb i'.castSucc),
            f₀ (thetaPathVertex k l hk jb i'.succ)) ∈
            Finset.univ.image (fun i : Fin r ↦
              s(loVert ⟨z i, hz_mem i⟩, hiVert ⟨z i, hz_mem i⟩)) := by
          rw [hEz]; exact hB_mem jb i'
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp he_mem
        refine ⟨⟨i.val, hr ▸ i.isLt⟩, ?_⟩
        have hdiff := congrArg edgeDiff heq
        rw [edgeDiff_mk_of_lt (loVert_lt_hiVert _), ← hiVert_sub_loVert _,
          edgeDiff_mk_of_lt (f₀.strictMono
            (strictMono_thetaPathVertex k l hk jb i'.castSucc_lt_succ))] at hdiff
        exact hdiff
    have hfun := hz'_smono.eq_of_range_eq hdb_smono hrange
    exact fun i ↦ congrFun hfun i
  have hx_form := h_branch_formula hsk x hx_mem hx_mono hex_inj j hEx_B
  have hy_form := h_branch_formula htk y hy_mem hy_mono hey_inj j' hEy_B
  have hxy_inj : Function.Injective (Sum.elim x y) := by
    intro a b hab
    cases a with
    | inl i₁ =>
      cases b with
      | inl i₂ =>
        congr 1
        have h1 : (⟨x i₁, hx_mem i₁⟩ : diffSetOfGraph G) = ⟨x i₂, hx_mem i₂⟩ := Subtype.ext hab
        exact hex_inj ((edge_eq_iff_diff_eq _ _).mpr h1)
      | inr j₂ => exact (hdisj_val i₁ j₂ hab).elim
    | inr j₁ =>
      cases b with
      | inl i₂ => exact (hdisj_val i₂ j₁ hab.symm).elim
      | inr j₂ =>
        congr 1
        have h1 : (⟨y j₁, hy_mem j₁⟩ : diffSetOfGraph G) = ⟨y j₂, hy_mem j₂⟩ := Subtype.ext hab
        exact hey_inj ((edge_eq_iff_diff_eq _ _).mpr h1)
  refine ⟨hsk, htk, ⟨(f₀, j, j'), ⟨hjj', hx_form, hy_form⟩, ?_⟩, hxy_inj⟩
  rintro ⟨f₁, ja, jb⟩ ⟨hjab, hxa, hyb⟩
  have hC_in_f₁ : ∀ e ∈ C.edges, e ∈ f₁.toSubgraph.edgeSet := by
    intro e he
    have heM : e ∈ Ex ∪ Ey := by
      have h1 : e ∈ EM := hEM_eq ▸ List.mem_toFinset.mpr he
      exact h1
    rcases Finset.mem_union.mp heM with hEx_e | hEy_e
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hEx_e
      let ik : Fin k := ⟨i.val, hsk ▸ i.isLt⟩
      have hlt_f₁ : (f₁ (thetaPathVertex k l hk ja ik.castSucc) : ℕ) <
          (f₁ (thetaPathVertex k l hk ja ik.succ) : ℕ) :=
        f₁.strictMono (strictMono_thetaPathVertex k l hk ja ik.castSucc_lt_succ)
      obtain ⟨hlo, hhi⟩ := endpoints_unique_of_diff hm (xd i) hlt_f₁ (hxa ik)
      dsimp [ex]
      rw [← hlo, ← hhi]
      exact Subgraph.mem_edgeSet.mpr (f₁.toSubgraph_adj_apply.mpr
        (thetaGraph_adj_thetaPathVertex_succ hk ja ik))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hEy_e
      let ik : Fin k := ⟨i.val, htk ▸ i.isLt⟩
      have hlt_f₁ : (f₁ (thetaPathVertex k l hk jb ik.castSucc) : ℕ) <
          (f₁ (thetaPathVertex k l hk jb ik.succ) : ℕ) :=
        f₁.strictMono (strictMono_thetaPathVertex k l hk jb ik.castSucc_lt_succ)
      obtain ⟨hlo, hhi⟩ := endpoints_unique_of_diff hm (yd i) hlt_f₁ (hyb ik)
      dsimp [ey]
      rw [← hlo, ← hhi]
      exact Subgraph.mem_edgeSet.mpr (f₁.toSubgraph_adj_apply.mpr
        (thetaGraph_adj_thetaPathVertex_succ hk jb ik))
  have hsub_eq : f₁.toSubgraph = f₀.toSubgraph :=
    hK₀_uniq f₁.toSubgraph ⟨f₁.isOrderedInducedCopy_toSubgraph, hC_in_f₁⟩
  have hf_eq : f₁ = f₀ := OrderedEmbedding.toSubgraph_injective hsub_eq
  subst hf_eq
  let i₀ : Fin k := ⟨0, by omega⟩
  have hja_eq : ja = j := by
    have h0 := (hxa i₀).symm.trans (hx_form i₀)
    have hlt_ja : (f₁ (thetaPathVertex k l hk ja i₀.castSucc) : ℕ) <
        (f₁ (thetaPathVertex k l hk ja i₀.succ) : ℕ) :=
      f₁.strictMono (strictMono_thetaPathVertex k l hk ja i₀.castSucc_lt_succ)
    have hlt_j : (f₁ (thetaPathVertex k l hk j i₀.castSucc) : ℕ) <
        (f₁ (thetaPathVertex k l hk j i₀.succ) : ℕ) :=
      f₁.strictMono (strictMono_thetaPathVertex k l hk j i₀.castSucc_lt_succ)
    obtain ⟨_, h2⟩ := nat_pow_sub_pow_inj hm
      ((expOfPow_lt_iff hm).mpr hlt_ja) ((expOfPow_lt_iff hm).mpr hlt_j)
      (by rw [pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm]; exact h0)
    have hv := f₁.injective (expOfPow_injective hm h2)
    have hsucc_eq : i₀.succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hsucc_eq, thetaPathVertex_succ_mid hk ja ⟨0, by omega⟩,
      thetaPathVertex_succ_mid hk j ⟨0, by omega⟩] at hv
    exact (ThetaVert.mid.inj hv).1
  have hjb_eq : jb = j' := by
    have h0 := (hyb i₀).symm.trans (hy_form i₀)
    have hlt_jb : (f₁ (thetaPathVertex k l hk jb i₀.castSucc) : ℕ) <
        (f₁ (thetaPathVertex k l hk jb i₀.succ) : ℕ) :=
      f₁.strictMono (strictMono_thetaPathVertex k l hk jb i₀.castSucc_lt_succ)
    have hlt_j' : (f₁ (thetaPathVertex k l hk j' i₀.castSucc) : ℕ) <
        (f₁ (thetaPathVertex k l hk j' i₀.succ) : ℕ) :=
      f₁.strictMono (strictMono_thetaPathVertex k l hk j' i₀.castSucc_lt_succ)
    obtain ⟨_, h2⟩ := nat_pow_sub_pow_inj hm
      ((expOfPow_lt_iff hm).mpr hlt_jb) ((expOfPow_lt_iff hm).mpr hlt_j')
      (by rw [pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm]; exact h0)
    have hv := f₁.injective (expOfPow_injective hm h2)
    have hsucc_eq : i₀.succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hsucc_eq, thetaPathVertex_succ_mid hk jb ⟨0, by omega⟩,
      thetaPathVertex_succ_mid hk j' ⟨0, by omega⟩] at hv
    exact (ThetaVert.mid.inj hv).1
  rw [hja_eq, hjb_eq]

/-- **Claim 3.1** (`\label{clm:31}` of `arXiv:2409.04809`): for $k \ge 2$, any
$\ell \in \mathbb{N}$, and $s, t \ge 1$ with $s + t \le 2k$, if $x_1 \le \dots \le x_s$ and
$y_1 \le \dots \le y_t$ are monotone tuples in `diffSetOfGraph G` with $\sum_i x_i = \sum_j y_j$,
then either $s = t$ and $x = y$, or $s = t = k$ and $x, y$ are the consecutive differences along
two distinct ascending branches of a unique ordered induced copy of $\Theta_{k,\ell}$ in $G$, with
all $2k$ terms distinct. -/
theorem claim_3_1 {k l : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (powSet (2 * k + 1))}
    (hcyc : HasUniqueShortCycleThetaCopy G k l (2 * k))
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s + t ≤ 2 * k)
    {x : Fin s → ℕ} {y : Fin t → ℕ}
    (hx_mem : ∀ i, x i ∈ diffSetOfGraph G) (hy_mem : ∀ j, y j ∈ diffSetOfGraph G)
    (hx_mono : Monotone x) (hy_mono : Monotone y)
    (hsum : ∑ i, x i = ∑ j, y j) :
    (∃ hst_eq : s = t, ∀ i : Fin s, x i = y ⟨i.val, hst_eq ▸ i.isLt⟩) ∨
      ∃ (hsk : s = k) (htk : t = k),
        (∃! p : OrderedEmbedding (thetaGraph k l) G × Fin l × Fin l,
          p.2.1 ≠ p.2.2 ∧
          (∀ i : Fin k,
            x ⟨i.val, hsk ▸ i.isLt⟩ =
              (p.1 (thetaPathVertex k l hk p.2.1 i.succ) : ℕ) -
                (p.1 (thetaPathVertex k l hk p.2.1 i.castSucc) : ℕ)) ∧
          (∀ i : Fin k,
            y ⟨i.val, htk ▸ i.isLt⟩ =
              (p.1 (thetaPathVertex k l hk p.2.2 i.succ) : ℕ) -
                (p.1 (thetaPathVertex k l hk p.2.2 i.castSucc) : ℕ))) ∧
        Function.Injective (Sum.elim x y) := by
  have hmain : ∀ (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s + t ≤ 2 * k)
      (_ : s + t = n) {x : Fin s → ℕ} {y : Fin t → ℕ},
      (∀ i, x i ∈ diffSetOfGraph G) → (∀ j, y j ∈ diffSetOfGraph G) →
      Monotone x → Monotone y → ∑ i, x i = ∑ j, y j →
      (∃ hst_eq : s = t, ∀ i : Fin s, x i = y ⟨i.val, hst_eq ▸ i.isLt⟩) ∨
        ∃ (hsk : s = k) (htk : t = k),
          (∃! p : OrderedEmbedding (thetaGraph k l) G × Fin l × Fin l,
            p.2.1 ≠ p.2.2 ∧
            (∀ i : Fin k,
              x ⟨i.val, hsk ▸ i.isLt⟩ =
                (p.1 (thetaPathVertex k l hk p.2.1 i.succ) : ℕ) -
                  (p.1 (thetaPathVertex k l hk p.2.1 i.castSucc) : ℕ)) ∧
            (∀ i : Fin k,
              y ⟨i.val, htk ▸ i.isLt⟩ =
                (p.1 (thetaPathVertex k l hk p.2.2 i.succ) : ℕ) -
                  (p.1 (thetaPathVertex k l hk p.2.2 i.castSucc) : ℕ))) ∧
          Function.Injective (Sum.elim x y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s t hs ht hst hstn x y hx_mem hy_mem hx_mono hy_mono hsum
      by_cases hdisj : ∀ (i : Fin s) (j : Fin t), x i ≠ y j
      · exact Or.inr (claim_3_1_disjoint hk hcyc hs ht hst hx_mem hy_mem
          hx_mono hy_mono hsum hdisj)
      · push Not at hdisj
        obtain ⟨i₀, j₀, hij⟩ := hdisj
        left
        by_cases hs1 : s = 1
        · subst hs1
          have ht1 : t = 1 := by
            by_contra htne
            obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin t, j₁ ≠ j₀ := by
              by_cases h0 : j₀ = ⟨0, by omega⟩
              · exact ⟨⟨1, by omega⟩, fun heq ↦ by
                  have := congrArg Fin.val (heq.trans h0); simp at this⟩
              · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
            have hle_sum : y j₀ + y j₁ ≤ ∑ j : Fin t, y j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              exact Nat.add_le_add_left
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩)) _
            have hpos := pos_of_mem_diffSetOfGraph (hy_mem j₁)
            fin_cases i₀
            change x 0 = y j₀ at hij
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
            omega
          subst ht1
          refine ⟨rfl, fun i ↦ ?_⟩
          fin_cases i; fin_cases i₀; fin_cases j₀; exact hij
        · by_cases ht1 : t = 1
          · subst ht1
            have hs1' : s = 1 := by
              by_contra hsne
              obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin s, i₁ ≠ i₀ := by
                by_cases h0 : i₀ = ⟨0, by omega⟩
                · exact ⟨⟨1, by omega⟩, fun heq ↦ by
                    have := congrArg Fin.val (heq.trans h0); simp at this⟩
                · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
              have hle_sum : x i₀ + x i₁ ≤ ∑ i : Fin s, x i := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
                exact Nat.add_le_add_left
                  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩)) _
              have hpos := pos_of_mem_diffSetOfGraph (hx_mem i₁)
              fin_cases j₀
              change x i₀ = y 0 at hij
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
              omega
            subst hs1'
            refine ⟨rfl, fun i ↦ ?_⟩
            fin_cases i; fin_cases i₀; fin_cases j₀; exact hij
          · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
            let x' : Fin s' → ℕ := fun i ↦ x (i₀.succAbove i)
            let y' : Fin t' → ℕ := fun j ↦ y (j₀.succAbove j)
            have hx'_sum : ∑ i, x' i = ∑ j, y' j := by
              have h1 := Fin.sum_univ_succAbove x i₀
              have h2 := Fin.sum_univ_succAbove y j₀
              dsimp [x', y']; omega
            have hrec := ih (s' + t') (by omega) s' t' (by omega) (by omega) (by omega) rfl
              (fun i ↦ hx_mem _) (fun j ↦ hy_mem _)
              (hx_mono.comp (Fin.strictMono_succAbove i₀).monotone)
              (hy_mono.comp (Fin.strictMono_succAbove j₀).monotone) hx'_sum
            rcases hrec with ⟨hst', hxy'⟩ | ⟨hsk, _, _, _⟩
            · subst hst'
              have hx'eq : x' = y' := funext hxy'
              have hperm : (List.ofFn x).Perm (List.ofFn y) := by
                rw [List.perm_iff_count]
                intro a
                have hcx : (List.ofFn x).count a =
                    (if x i₀ = a then 1 else 0) + (List.ofFn x').count a := by
                  simp only [List.count_ofFn, Finset.card_filter]
                  exact Fin.sum_univ_succAbove
                    (fun i : Fin (s' + 1) ↦ if x i = a then 1 else 0) i₀
                have hcy : (List.ofFn y).count a =
                    (if y j₀ = a then 1 else 0) + (List.ofFn y').count a := by
                  simp only [List.count_ofFn, Finset.card_filter]
                  exact Fin.sum_univ_succAbove
                    (fun j : Fin (s' + 1) ↦ if y j = a then 1 else 0) j₀
                rw [hcx, hcy, hij, hx'eq]
              have hfun : x = y := List.ofFn_injective
                (hperm.eq_of_pairwise' (list_pairwise_le_of_monotone hx_mono)
                  (list_pairwise_le_of_monotone hy_mono))
              exact ⟨rfl, fun i ↦ congrFun hfun i⟩
            · omega
  exact hmain (s + t) s t hs ht hst rfl hx_mem hy_mem hx_mono hy_mono hsum

end Papers.arxiv_2409_04809
