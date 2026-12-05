module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.Avoidability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pair-Coloring Lower Bound for Avoidable 3-Graphs

Formalizes Section 2.3 (`main.tex:258-365`) of Conlon, Fox, Gunby, He, Mubayi, Suk, and
Verstraëte, *On Off-Diagonal Hypergraph Ramsey Numbers* (`arXiv:2404.02021`): Property 3
(`HasNoBlueTripartite`), ordered tripartite subset extraction (`exists_ordered_tripartite_sub`),
extension-counting framework, Claim 2 (`card_bad_f_jr_K_le`, with sharpness example
`exists_counterexample_claim_jr_linear_n` for the quadratic regime `32 * t ^ 2 ≤ n` satisfied by
`t = n ^ ε`), Claim 1 (`card_slow_step_le`), Lemma 2.5 (`card_blue_pair_functions_le`), and the
uniform-sampling corollary `exists_pairColoring_no_blue_Knnn_of_table`. Standard Lean axioms only.
-/

namespace Papers.arxiv_2404_02021
open TauCeti.UniformHypergraph Finset
public section

/-! ## Shared Combinatorial and Analytic Helpers -/

private lemma card_compl_add {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    #S + #(Finset.univ \ S) = Fintype.card α := by
  rw [card_sdiff_of_subset (subset_univ S), card_univ]; have := card_le_univ S; omega
private lemma card_sdiff_mul_le_sum {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℕ) (M : ℕ) [DecidablePred fun i : α ↦ a i ≤ M] :
    #(Finset.univ \ Finset.univ.filter fun i ↦ a i ≤ M) * (M + 1) ≤ ∑ i : α, a i := by
  let S := Finset.univ \ Finset.univ.filter fun i ↦ a i ≤ M
  exact ((by simp : #S * (M + 1) = ∑ _ ∈ S, (M + 1)).trans_le (Finset.sum_le_sum fun _ hi ↦
    Nat.lt_of_not_le fun hle ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hle⟩))).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
private lemma card_filter_forall_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (S : Finset α) (T : α → Finset β) [DecidablePred fun f : α → β ↦ ∀ a ∈ S, f a ∈ T a] :
    #(Finset.univ.filter fun f : α → β ↦ ∀ a ∈ S, f a ∈ T a) =
      (∏ a ∈ S, #(T a)) * (Fintype.card β) ^ (Fintype.card α - #S) := by
  have heq : (Finset.univ.filter fun f : α → β ↦ ∀ a ∈ S, f a ∈ T a) =
      Fintype.piFinset fun a : α ↦ if a ∈ S then T a else Finset.univ := by
    ext f; rw [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun ⟨_, h⟩ a ↦ by split_ifs with ha; exacts [h a ha, mem_univ _],
      fun h ↦ ⟨mem_univ _, fun a ha ↦ by simpa [ha] using h a⟩⟩
  rw [heq, Fintype.card_piFinset, show (∏ a : α, #(if a ∈ S then T a else Finset.univ)) =
      ∏ a : α, (if a ∈ S then #(T a) else Fintype.card β) from Finset.prod_congr rfl fun a _ ↦ by
      split_ifs <;> simp, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const, show (Finset.univ.filter fun a : α ↦ a ∉ S) = Finset.univ \ S by ext; simp,
    card_sdiff_of_subset (subset_univ S), card_univ]
private lemma card_filter_card_le {n k : ℕ} :
    #(Finset.univ.filter fun B : Finset (Fin n) ↦ #B ≤ k) =
      (Finset.range (k + 1)).sum fun s ↦ n.choose s := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))
    fun _ hB ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hB).2)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
  rw [show (Finset.univ.filter fun B : Finset (Fin n) ↦ #B ≤ k).filter (fun B ↦ #B = s) =
      Finset.univ.powersetCard s by ext B; simp only [mem_filter, mem_univ, true_and,
      mem_powersetCard, subset_univ]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hsle, h⟩⟩,
    card_powersetCard, card_univ, Fintype.card_fin]
private lemma rpow_sq_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ ((1 : ℝ) / 2) = x := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num
private lemma rpow_four_quarter {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ ((1 : ℝ) / 4) = x := by
  rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx]; norm_num
private lemma rpow_add_one_eq {x : ℝ} (hx : 0 < x) {p q : ℝ} (hpq : p + q = 1) :
    x ^ p * x ^ q = x := by rw [← Real.rpow_add hx, hpq, Real.rpow_one]
private lemma log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) : Real.log x ≤ x ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h1; exact (le_div_iff₀' hp).mpr (by linarith)
private lemma two_le_of_four_le_rpow {t : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (ht : (4 : ℝ) ≤ (t : ℝ) ^ (3 * ε / 20)) : 2 ≤ t := by
  by_contra hlt; linarith [Real.rpow_le_one (Nat.cast_nonneg t)
    (by exact_mod_cast (by omega : t ≤ 1)) (by positivity : 0 ≤ 3 * ε / 20)]
private lemma two_le_ceil_four_rpow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    2 ≤ Nat.ceil ((4 : ℝ) ^ (20 / (3 * ε))) := by
  have h20 : (1 : ℝ) ≤ 20 / (3 * ε) := (one_le_div (by positivity)).mpr (by linarith)
  exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 4).trans <| (Real.rpow_one 4).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) h20)).trans (Nat.le_ceil _)
private lemma four_le_rpow_of_ceil_le {t : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (ht : Nat.ceil ((4 : ℝ) ^ (20 / (3 * ε))) ≤ t) : (4 : ℝ) ≤ (t : ℝ) ^ (3 * ε / 20) := by
  have h2 := Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp ht)
    (by positivity : 0 ≤ 3 * ε / 20)
  rwa [← Real.rpow_mul (by positivity), show (20 / (3 * ε)) * (3 * ε / 20) = 1 by field_simp,
    Real.rpow_one] at h2
private lemma exp_comb_le_rpow {t m : ℕ} {ε : ℝ} (ht2 : 2 ≤ t)
    (hle : Real.log 2 * t + Real.log ((m + 1 : ℕ) : ℝ) * (8 * t ^ 2 : ℝ) ≤
      Real.log 2 * (ε * m / 12)) :
    (2 : ℝ) ^ t * ((m + 1 : ℕ) : ℝ) ^ (8 * t ^ 2) ≤ (t : ℝ) ^ (ε * (m : ℝ) / 12) := by
  have htpos : (0 : ℝ) < t := (by positivity)
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity)
  have hm0 : 0 ≤ ε * (m : ℝ) / 12 := by
    by_contra hlt; push Not at hlt
    have := hle.trans_lt (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hlt)
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1) : (1 : ℝ) ≤ (m + 1 : ℕ))
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hnn : 0 ≤ Real.log 2 * t + Real.log ((m + 1 : ℕ) : ℝ) * (8 * t ^ 2 : ℝ) := by positivity
    linarith
  have hlogt := Real.log_le_log (by norm_num) (by exact_mod_cast ht2 : (2 : ℝ) ≤ t)
  have hlog_le : Real.log 2 * t + Real.log ((m + 1 : ℕ) : ℝ) * ((8 * t ^ 2 : ℕ) : ℝ) ≤
      Real.log (t : ℝ) * (ε * (m : ℝ) / 12) := by
    have := mul_le_mul_of_nonneg_right hlogt hm0; push_cast at hle ⊢; linarith
  rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) (8 * t ^ 2),
    Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hm1pos, Real.rpow_def_of_pos htpos,
    ← Real.exp_add]; exact Real.exp_le_exp.mpr hlog_le

/-! ## Section 1: Property 3 and Ordered Tripartite Subsets -/

/-- Property 3 for a 3-table `g`: every triple of color subsets of size at least
`t ^ (1 - ε)` contains a red (`false`) triple. -/
def HasNoBlueTripartite {t : ℕ} (ε : ℝ) (g : Fin t → Fin t → Fin t → Bool) : Prop :=
  ∀ X Y Z : Finset (Fin t), (t : ℝ) ^ (1 - ε) ≤ (#X : ℝ) →
    (t : ℝ) ^ (1 - ε) ≤ (#Y : ℝ) → (t : ℝ) ^ (1 - ε) ≤ (#Z : ℝ) →
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, g x y z = false

/-- Definitional characterization of `HasNoBlueTripartite`. -/
lemma hasNoBlueTripartite_iff {t : ℕ} {ε : ℝ} {g : Fin t → Fin t → Fin t → Bool} :
    HasNoBlueTripartite ε g ↔ ∀ X Y Z : Finset (Fin t), (t : ℝ) ^ (1 - ε) ≤ (#X : ℝ) →
      (t : ℝ) ^ (1 - ε) ≤ (#Y : ℝ) → (t : ℝ) ^ (1 - ε) ≤ (#Z : ℝ) →
      ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, g x y z = false := Iff.rfl

private def embSlice {N : ℕ} (A : Finset (Fin N)) (a b : ℕ) (hb : b ≤ #A) : Finset (Fin N) :=
  (Finset.Ico a b).attach.image fun x ↦ A.orderEmbOfFin rfl ⟨x.1, (mem_Ico.mp x.2).2.trans_le hb⟩
private lemma embSlice_subset {N : ℕ} (A : Finset (Fin N)) (a b : ℕ) (hb : b ≤ #A) :
    embSlice A a b hb ⊆ A := fun _ hx ↦ by
  rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact orderEmbOfFin_mem A rfl _
private lemma embSlice_card {N : ℕ} (A : Finset (Fin N)) (a b : ℕ) (hb : b ≤ #A) :
    #(embSlice A a b hb) = b - a := by
  rw [embSlice, card_image_of_injective _ fun x y h ↦ Subtype.ext (by
    have := Fin.mk.inj ((A.orderEmbOfFin rfl).injective h); omega), card_attach, Nat.card_Ico]
private lemma exists_ordered_bipartite_sub {N m : ℕ} {U V : Finset (Fin N)}
    (hUV : Disjoint U V) (hU : 2 * m ≤ #U) (hV : 2 * m ≤ #V) :
    ∃ I K : Finset (Fin N), #I = m ∧ #K = m ∧
      ((I ⊆ U ∧ K ⊆ V) ∨ (I ⊆ V ∧ K ⊆ U)) ∧ ∀ i ∈ I, ∀ k ∈ K, i < k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, ∅, rfl, rfl, Or.inl ⟨empty_subset _, empty_subset _⟩, fun _ hi ↦ by simp at hi⟩
  have hne : U.orderEmbOfFin rfl ⟨m - 1, by omega⟩ ≠ V.orderEmbOfFin rfl ⟨m - 1, by omega⟩ :=
    fun h ↦ Finset.disjoint_left.mp hUV
      (orderEmbOfFin_mem U rfl _) (h ▸ orderEmbOfFin_mem V rfl _)
  have mkp : ∀ {A B : Finset (Fin N)} (_ : 2 * m ≤ #A) (hb : 2 * m ≤ #B),
      A.orderEmbOfFin rfl ⟨m - 1, by omega⟩ < B.orderEmbOfFin rfl ⟨m - 1, by omega⟩ →
      ∃ I K : Finset (Fin N), #I = m ∧ #K = m ∧ I ⊆ A ∧ K ⊆ B ∧ ∀ i ∈ I, ∀ k ∈ K, i < k := by
    intro A B ha hb hlt
    refine ⟨embSlice A 0 m (by omega), embSlice B m (2 * m) hb, by simp [embSlice_card],
      by simp [embSlice_card]; omega, embSlice_subset _ _ _ _, embSlice_subset _ _ _ _,
      fun i hi k hk ↦ ?_⟩
    rcases mem_image.mp hi with ⟨x, _, rfl⟩; rcases mem_image.mp hk with ⟨y, _, rfl⟩
    have hx := mem_Ico.mp x.2; have hy := mem_Ico.mp y.2
    exact (((A.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt hlt).trans
      ((B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨I, K, hI, hK, h1, h2, h3⟩ := mkp hU hV hlt; exact ⟨I, K, hI, hK, Or.inl ⟨h1, h2⟩, h3⟩
  · obtain ⟨I, K, hI, hK, h1, h2, h3⟩ := mkp hV hU hlt; exact ⟨I, K, hI, hK, Or.inr ⟨h1, h2⟩, h3⟩
private lemma ordered_tripartite_aux {N m : ℕ} (hm : 1 ≤ m) {S T U : Finset (Fin N)}
    (hTU : Disjoint T U) (hS : 3 * m ≤ #S) (hT : 3 * m ≤ #T) (hU : 3 * m ≤ #U)
    (hST : S.orderEmbOfFin rfl ⟨m - 1, by omega⟩ < T.orderEmbOfFin rfl ⟨m - 1, by omega⟩)
    (hSU : S.orderEmbOfFin rfl ⟨m - 1, by omega⟩ < U.orderEmbOfFin rfl ⟨m - 1, by omega⟩) :
    ∃ I J K : Finset (Fin N), #I = m ∧ #J = m ∧ #K = m ∧
      ((I ⊆ S ∧ J ⊆ T ∧ K ⊆ U) ∨ (I ⊆ S ∧ J ⊆ U ∧ K ⊆ T)) ∧
      (∀ i ∈ I, ∀ j ∈ J, i < j) ∧ (∀ j ∈ J, ∀ k ∈ K, j < k) := by
  let s₀ := S.orderEmbOfFin rfl ⟨m - 1, by omega⟩; let I := embSlice S 0 m (by omega)
  have hIs0 : ∀ i ∈ I, i ≤ s₀ := fun i hi ↦ by
    rcases mem_image.mp hi with ⟨x, _, rfl⟩
    exact (S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by have := (mem_Ico.mp x.2).2; omega))
  have htail : ∀ {W : Finset (Fin N)} (hW : 3 * m ≤ #W),
      s₀ < W.orderEmbOfFin rfl ⟨m - 1, by omega⟩ → 2 * m ≤ #(W.filter (s₀ < ·)) :=
    fun {W} hW hlt ↦ (by omega : 2 * m ≤ 3 * m - m).trans
      ((embSlice_card W m (3 * m) hW) ▸ card_le_card fun w hw ↦ by
        rcases mem_image.mp hw with ⟨x, _, rfl⟩; have hx := mem_Ico.mp x.2
        exact mem_filter.mpr ⟨orderEmbOfFin_mem W rfl _,
          hlt.trans ((W.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))⟩)
  obtain ⟨J, K, hJcard, hKcard, hJKsub, hJKord⟩ := exists_ordered_bipartite_sub
    (hTU.mono (filter_subset _ _) (filter_subset _ _)) (htail hT hST) (htail hU hSU)
  refine ⟨I, J, K, by simp [I, embSlice_card], hJcard, hKcard, ?_, fun i hi j hj ↦
    (hIs0 i hi).trans_lt (hJKsub.elim (fun h ↦ (mem_filter.mp (h.1 hj)).2)
      (fun h ↦ (mem_filter.mp (h.1 hj)).2)), hJKord⟩
  rcases hJKsub with ⟨hJT, hKU⟩ | ⟨hJU, hKT⟩
  · exact Or.inl ⟨embSlice_subset _ _ _ _, hJT.trans (filter_subset _ _),
      hKU.trans (filter_subset _ _)⟩
  · exact Or.inr ⟨embSlice_subset _ _ _ _, hJU.trans (filter_subset _ _),
      hKT.trans (filter_subset _ _)⟩

/-- Extract ordered `m`-element subsets `I < J < K` (in one of the six part permutations) from
three pairwise disjoint subsets of `Fin N` of size at least `3 * m`. -/
theorem exists_ordered_tripartite_sub {N m : ℕ} {A B C : Finset (Fin N)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : 3 * m ≤ #A) (hB : 3 * m ≤ #B) (hC : 3 * m ≤ #C) :
    ∃ I J K : Finset (Fin N), #I = m ∧ #J = m ∧ #K = m ∧
      ((I ⊆ A ∧ J ⊆ B ∧ K ⊆ C) ∨ (I ⊆ A ∧ J ⊆ C ∧ K ⊆ B) ∨
       (I ⊆ B ∧ J ⊆ A ∧ K ⊆ C) ∨ (I ⊆ B ∧ J ⊆ C ∧ K ⊆ A) ∨
       (I ⊆ C ∧ J ⊆ A ∧ K ⊆ B) ∨ (I ⊆ C ∧ J ⊆ B ∧ K ⊆ A)) ∧
      (∀ i ∈ I, ∀ j ∈ J, i < j) ∧ (∀ j ∈ J, ∀ k ∈ K, j < k) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, ∅, ∅, rfl, rfl, rfl, Or.inl ⟨empty_subset _, empty_subset _, empty_subset _⟩,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hne : ∀ {U V : Finset (Fin N)} (_ : 3 * m ≤ #U) (_ : 3 * m ≤ #V), Disjoint U V →
      U.orderEmbOfFin rfl ⟨m - 1, by omega⟩ ≠ V.orderEmbOfFin rfl ⟨m - 1, by omega⟩ :=
    fun {U V} _ _ hUV h ↦ Finset.disjoint_left.mp hUV
      (orderEmbOfFin_mem U rfl _) (h ▸ orderEmbOfFin_mem V rfl _)
  rcases lt_or_gt_of_ne (hne hA hB hAB) with hab | hba
  · rcases lt_or_gt_of_ne (hne hA hC hAC) with hac | hca
    · obtain ⟨I, J, K, h1, h2, h3, h4, h5, h6⟩ := ordered_tripartite_aux hm hBC hA hB hC hab hac
      exact ⟨I, J, K, h1, h2, h3, h4.elim Or.inl (Or.inr ∘ Or.inl), h5, h6⟩
    · obtain ⟨I, J, K, h1, h2, h3, h4, h5, h6⟩ :=
        ordered_tripartite_aux hm hAB hC hA hB hca (hca.trans hab)
      refine ⟨I, J, K, h1, h2, h3, ?_, h5, h6⟩; rcases h4 with h | h <;> simp [h]
  · rcases lt_or_gt_of_ne (hne hB hC hBC) with hbc | hcb
    · obtain ⟨I, J, K, h1, h2, h3, h4, h5, h6⟩ := ordered_tripartite_aux hm hAC hB hA hC hba hbc
      refine ⟨I, J, K, h1, h2, h3, ?_, h5, h6⟩; rcases h4 with h | h <;> simp [h]
    · obtain ⟨I, J, K, h1, h2, h3, h4, h5, h6⟩ :=
        ordered_tripartite_aux hm hAB hC hA hB (hcb.trans hba) hcb
      refine ⟨I, J, K, h1, h2, h3, ?_, h5, h6⟩; rcases h4 with h | h <;> simp [h]

/-! ## Section 2: Extension-Counting Framework -/

/-- Number of compatible colors `c : Fin t` across `(i, k)` after revealing `fJ`. -/
def extCount {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (i k : Fin n) : ℕ :=
  #(Finset.univ.filter fun c : Fin t ↦ ∀ j : Fin r, g ((fJ j).1 i) ((fJ j).2 k) c = true)

lemma extCount_def {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (i k : Fin n) :
    extCount g r fJ i k = #(Finset.univ.filter fun c : Fin t ↦
      ∀ j : Fin r, g ((fJ j).1 i) ((fJ j).2 k) c = true) := by rfl

/-- Total number of compatible extensions `P(f_{J_r}) = ∏_{i, k} extCount g r fJ i k`. -/
def extProd {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) : ℕ :=
  ∏ i : Fin n, ∏ k : Fin n, extCount g r fJ i k

lemma extProd_def {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) :
    extProd g r fJ = ∏ i : Fin n, ∏ k : Fin n, extCount g r fJ i k := by rfl

/-- Sum of compatible color counts `S(f_{J_r}) = ∑_{i, k} extCount g r fJ i k`. -/
def extSum {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) : ℕ :=
  ∑ i : Fin n, ∑ k : Fin n, extCount g r fJ i k

lemma extSum_def {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) :
    extSum g r fJ = ∑ i : Fin n, ∑ k : Fin n, extCount g r fJ i k := by rfl

/-- Colors `c : Fin t` for `(i, j_r)` allowed under Markov's slowness bound across `K`. -/
def allowedColorsI {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (fK : Fin n → Fin t) (i : Fin n) :
    Finset (Fin t) :=
  Finset.univ.filter fun c : Fin t ↦
    ∑ k : Fin n, (extCount g r fJ i k - #(Finset.univ.filter fun z : Fin t ↦
      (∀ j : Fin r, g ((fJ j).1 i) ((fJ j).2 k) z = true) ∧ g c (fK k) z = true)) ≤ 8 * t

lemma allowedColorsI_def {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (fK : Fin n → Fin t) (i : Fin n) :
    allowedColorsI g r fJ fK i = Finset.univ.filter fun c : Fin t ↦
      ∑ k : Fin n, (extCount g r fJ i k - #(Finset.univ.filter fun z : Fin t ↦
        (∀ j : Fin r, g ((fJ j).1 i) ((fJ j).2 k) z = true) ∧ g c (fK k) z = true)) ≤ 8 * t := by
  rfl

private def compatSet {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (i k : Fin n) : Finset (Fin t) :=
  Finset.univ.filter fun c : Fin t ↦ ∀ j : Fin r, g ((fJ j).1 i) ((fJ j).2 k) c = true
private lemma extCount_le_t {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (i k : Fin n) : extCount g r fJ i k ≤ t :=
  (extCount_def g r fJ i k ▸ card_filter_le _ _).trans (by simp)
private lemma compatSet_snoc {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t))
    (fjr : (Fin n → Fin t) × (Fin n → Fin t)) (i k : Fin n) :
    compatSet g (r + 1) (Fin.snoc fJ fjr) i k =
      (compatSet g r fJ i k).filter fun z ↦ g (fjr.1 i) (fjr.2 k) z = true := by
  ext z; simp only [compatSet, mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last r)⟩,
    fun ⟨h1, h2⟩ j ↦ Fin.lastCases (by simpa using h2) (fun j' ↦ by simpa using h1 j') j⟩
private lemma extCount_snoc_le {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t))
    (fjr : (Fin n → Fin t) × (Fin n → Fin t)) (i k : Fin n) :
    extCount g (r + 1) (Fin.snoc fJ fjr) i k ≤ extCount g r fJ i k := by
  change #(compatSet g (r + 1) (Fin.snoc fJ fjr) i k) ≤ #(compatSet g r fJ i k)
  rw [compatSet_snoc]; exact card_filter_le _ _
private lemma extProd_snoc_le {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (fjr : (Fin n → Fin t) × (Fin n → Fin t)) :
    extProd g (r + 1) (Fin.snoc fJ fjr) ≤ extProd g r fJ :=
  Finset.prod_le_prod fun i _ ↦ Finset.prod_le_prod fun k _ ↦ extCount_snoc_le g r fJ fjr i k
private lemma extSum_snoc_le {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (fjr : (Fin n → Fin t) × (Fin n → Fin t)) :
    extSum g (r + 1) (Fin.snoc fJ fjr) ≤ extSum g r fJ :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ extCount_snoc_le g r fJ fjr i k
private lemma extSum_zero {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool)
    (fJ : Fin 0 → (Fin n → Fin t) × (Fin n → Fin t)) : extSum g 0 fJ = n ^ 2 * t := by
  have hc : ∀ i k : Fin n, extCount g 0 fJ i k = t := fun i k ↦ by
    rw [extCount_def, Finset.filter_true_of_mem fun _ _ j ↦ j.elim0]; simp
  simp [extSum_def, hc, sq, mul_assoc]
private lemma sum_sub_nat_eq {α : Type*} (s : Finset α) {f g : α → ℕ}
    (hle : ∀ x ∈ s, g x ≤ f x) : (∑ x ∈ s, f x) - ∑ x ∈ s, g x = ∑ x ∈ s, (f x - g x) := by
  have hadd : (∑ x ∈ s, (f x - g x)) + ∑ x ∈ s, g x = ∑ x ∈ s, f x :=
    Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hle x hx)); omega
private lemma extSum_sub_snoc_eq {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)) (fjr : (Fin n → Fin t) × (Fin n → Fin t)) :
    extSum g r fJ - extSum g (r + 1) (Fin.snoc fJ fjr) = ∑ i : Fin n, ∑ k : Fin n,
      (extCount g r fJ i k - extCount g (r + 1) (Fin.snoc fJ fjr) i k) := by
  have h1 := extCount_snoc_le g r fJ fjr
  rw [extSum_def, extSum_def, sum_sub_nat_eq Finset.univ fun i _ ↦
    Finset.sum_le_sum fun k _ ↦ h1 i k]
  exact Finset.sum_congr rfl fun i _ ↦ sum_sub_nat_eq Finset.univ fun k _ ↦ h1 i k
private lemma mem_allowedColorsI_iff {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool) (r : ℕ)
    (fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t))
    (fjr : (Fin n → Fin t) × (Fin n → Fin t)) (i : Fin n) :
    fjr.1 i ∈ allowedColorsI g r fJ fjr.2 i ↔
      ∑ k : Fin n, (extCount g r fJ i k - extCount g (r + 1) (Fin.snoc fJ fjr) i k) ≤ 8 * t := by
  rw [allowedColorsI_def, mem_filter, and_iff_right (mem_univ _)]
  refine iff_of_eq (congrArg (· ≤ 8 * t) (Finset.sum_congr rfl fun k _ ↦ ?_))
  change _ = _ - #(compatSet g (r + 1) (Fin.snoc fJ fjr) i k)
  rw [compatSet_snoc, compatSet, Finset.filter_filter]
private lemma sum_choose_range_le {n k : ℕ} :
    (Finset.range (k + 1)).sum (fun s ↦ n.choose s) ≤ (n + 1) ^ k := by
  rw [← card_filter_card_le]
  let φ : Finset (Fin n) → Fin k → Option (Fin n) := fun B j ↦
    if h : j.1 < #B then some (B.orderEmbOfFin rfl ⟨j.1, h⟩) else none
  have hinj : Set.InjOn φ ((Finset.univ.filter fun B : Finset (Fin n) ↦ #B ≤ k) : Set _) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have hmem : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ #B ≤ k), ∀ x : Fin n,
        x ∈ B ↔ ∃ j : Fin k, φ B j = some x := fun B hB x ↦ by
      have hBk := (mem_filter.mp hB).2; refine ⟨fun hx ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · obtain ⟨i, hi⟩ := (range_orderEmbOfFin B rfl).symm.subset (mem_coe.mpr hx)
        exact ⟨⟨i.1, by omega⟩, by simp only [φ, i.2, ↓reduceDIte, hi]⟩
      · by_cases hlt : j.1 < #B
        · simp only [φ, hlt, ↓reduceDIte, Option.some.injEq] at hj
          exact hj ▸ orderEmbOfFin_mem B rfl _
        · simp [φ, hlt] at hj
    ext x; rw [hmem B₁ (mem_coe.mp hB₁) x, hmem B₂ (mem_coe.mp hB₂) x, hEq]
  exact (card_le_card_of_injOn φ (fun _ _ ↦ mem_univ _) hinj).trans (by
    simp [Fintype.card_pi, Fintype.card_option])
private lemma markov_prod_card {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB1 : 1 < B) {a : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haB : ∀ i, a i ≤ B) (δ₁ δ₂ : ℝ) (hδ1 : 0 < δ₁)
    (hprod : B ^ ((1 - δ₁) * (n : ℝ)) ≤ ∏ i : Fin n, a i) :
    let G := Finset.univ.filter fun i : Fin n ↦ B ^ (1 - δ₂) ≤ a i
    (#(Finset.univ \ G) : ℝ) * δ₂ < δ₁ * (n : ℝ) := by
  intro G; have hBpos : 0 < B := (by linarith); by_cases hne : (Finset.univ \ G).Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    have hBad_le : ∀ i ∈ Finset.univ \ G, a i < B ^ (1 - δ₂) := fun i hi ↦
      lt_of_not_ge fun hge ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hge⟩)
    have hBad_prod : ∏ i ∈ Finset.univ \ G, a i < (B ^ (1 - δ₂)) ^ #(Finset.univ \ G) := by
      rw [← Finset.mul_prod_erase (Finset.univ \ G) a hi₀]
      have hrest : ∏ i ∈ (Finset.univ \ G).erase i₀, a i ≤
          (B ^ (1 - δ₂)) ^ (#(Finset.univ \ G) - 1) :=
        (Finset.prod_le_prod₀ (fun i _ ↦ ha0 i) fun i hi ↦
          (hBad_le i (mem_of_mem_erase hi)).le).trans_eq
          (by rw [Finset.prod_const, card_erase_of_mem hi₀])
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hBad_le i₀ hi₀) hrest (ha0 i₀)
        (pow_pos (Real.rpow_pos_of_pos hBpos _) _)).trans_eq
        (by rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr ⟨i₀, hi₀⟩)])
    have hpow_lt : B ^ ((1 - δ₁) * (n : ℝ)) <
        B ^ ((#G : ℝ) + (1 - δ₂) * (#(Finset.univ \ G) : ℝ)) := by
      have hG : ∏ i ∈ G, a i ≤ B ^ #G :=
        (Finset.prod_le_prod₀ (fun i _ ↦ ha0 i) fun i _ ↦ haB i).trans_eq (by simp)
      have hsp : ∏ i : Fin n, a i = (∏ i ∈ G, a i) * ∏ i ∈ Finset.univ \ G, a i := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_univ G)]
      refine hprod.trans_lt (hsp ▸ (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hG hBad_prod
        (Finset.prod_nonneg fun _ _ ↦ ha0 _) (pow_pos hBpos _)).trans_eq ?_)
      rw [← Real.rpow_natCast B #G, ← Real.rpow_natCast (B ^ (1 - δ₂)) #(Finset.univ \ G),
        ← Real.rpow_mul hBpos.le, ← Real.rpow_add hBpos, mul_comm (1 - δ₂)]
    have hexp := (Real.rpow_lt_rpow_left_iff hB1).mp hpow_lt
    have hcard : (#G : ℝ) + (#(Finset.univ \ G) : ℝ) = (n : ℝ) := by
      exact_mod_cast (card_compl_add G).trans (Fintype.card_fin n)
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
    exact mul_pos hδ1 (by exact_mod_cast hn)

/-! ## Section 3: Claim 2 (`claim:jr`) — Bound and Sharpness Example -/

private lemma card_good_k_ge_of_prod {n t r : ℕ} {ε : ℝ} {g : Fin t → Fin t → Fin t → Bool}
    {fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)} {i : Fin n} (hε0 : 0 < ε) (ht : 2 ≤ t)
    (hn : 1 ≤ n) (hprod : (t : ℝ) ^ ((1 - 8 * (ε / 50)) * (n : ℝ)) ≤
      ∏ k : Fin n, (extCount g r fJ i k : ℝ)) :
    let G := Finset.univ.filter fun k : Fin n ↦ (t : ℝ) ^ (1 - ε) ≤ (extCount g r fJ i k : ℝ)
    21 * n ≤ 25 * #G := by
  intro G
  have hlt := markov_prod_card hn (Nat.one_lt_cast.mpr (by omega)) (fun _ ↦ Nat.cast_nonneg _)
    (fun k ↦ by exact_mod_cast extCount_le_t g r fJ i k) (8 * (ε / 50)) ε (by positivity) hprod
  have hB25 : 25 * #(Finset.univ \ G) < 4 * n := by
    exact_mod_cast (by linarith [lt_of_mul_lt_mul_right (by linarith :
      (#(Finset.univ \ G) : ℝ) * ε < (4 / 25 : ℝ) * n * ε) hε0.le] :
      (25 : ℝ) * (#(Finset.univ \ G) : ℝ) < 4 * (n : ℝ))
  have hc := (card_compl_add G).trans (Fintype.card_fin n); omega

/-- Claim 2 (`\label{claim:jr}`, `main.tex:336-338`): when `32 * t ^ 2 ≤ n` and
`2 ^ t * (n + 1) ^ (8 * t ^ 2) ≤ t ^ (ε * n / 12)`, at most
`2 ^ t * n.choose (8 * t) * t ^ ((1 - ε / 2) * n) ≤ t ^ ((1 - ε / 4) * n)` functions
`fK : Fin n → Fin t` yield `#(allowedColorsI g r fJ fK i) ≥ t ^ (1 - ε)`. -/
theorem card_bad_f_jr_K_le {t n r : ℕ} {ε : ℝ} {g : Fin t → Fin t → Fin t → Bool}
    {fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)} {i : Fin n}
    (hε0 : 0 < ε) (ht : 2 ≤ t) (hn : 32 * t ^ 2 ≤ n)
    (hn_exp : (2 : ℝ) ^ t * ((n + 1 : ℕ) : ℝ) ^ (8 * t ^ 2) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 12))
    (hg : HasNoBlueTripartite ε g)
    (hprod : (t : ℝ) ^ ((1 - 8 * (ε / 50)) * (n : ℝ)) ≤
      ∏ k : Fin n, (extCount g r fJ i k : ℝ)) :
    (#(Finset.univ.filter fun fK : Fin n → Fin t ↦
        (t : ℝ) ^ (1 - ε) ≤ (#(allowedColorsI g r fJ fK i) : ℝ)) : ℝ) ≤
      (2 : ℝ) ^ t * (n.choose (8 * t) : ℝ) * (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) ∧
    (2 : ℝ) ^ t * (n.choose (8 * t) : ℝ) * (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) ≤
      (t : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by classical
  have ht1 : (1 : ℝ) < t := Nat.one_lt_cast.mpr (by omega)
  have htpos : (0 : ℝ) < t := (by positivity); have hn1 : 1 ≤ n := (by nlinarith)
  let Bad := Finset.univ.filter fun fK : Fin n → Fin t ↦
    (t : ℝ) ^ (1 - ε) ≤ (#(allowedColorsI g r fJ fK i) : ℝ)
  let G := Finset.univ.filter fun k : Fin n ↦ (t : ℝ) ^ (1 - ε) ≤ (extCount g r fJ i k : ℝ)
  have hG21 : 21 * n ≤ 25 * #G := card_good_k_ge_of_prod hε0 ht hn1 hprod
  let badK : (Fin n → Fin t) → Fin t → Finset (Fin n) := fun fK x ↦
    Finset.univ.filter fun k : Fin n ↦ ∃ z ∈ compatSet g r fJ i k, g x (fK k) z = false
  have hbadK_le : ∀ fK : Fin n → Fin t, ∀ x ∈ allowedColorsI g r fJ fK i, #(badK fK x) ≤ 8 * t :=
    fun fK x hx ↦ by
      rw [allowedColorsI_def, mem_filter] at hx
      have hterm : ∀ k ∈ badK fK x, 1 ≤ extCount g r fJ i k - #(Finset.univ.filter fun z ↦
          (∀ j : Fin r, g ((fJ j).1 i) ((fJ j).2 k) z = true) ∧ g x (fK k) z = true) := by
        intro k hk; rcases (mem_filter.mp hk).2 with ⟨z, hz, hgz⟩
        have hsub : Finset.univ.filter (fun z' : Fin t ↦ (∀ j : Fin r,
            g ((fJ j).1 i) ((fJ j).2 k) z' = true) ∧ g x (fK k) z' = true) ⊆
            (compatSet g r fJ i k).erase z := fun z' hz' ↦ by
          have ⟨_, h1, h2⟩ := mem_filter.mp hz'
          exact mem_erase.mpr ⟨fun e ↦ by subst e; simp [hgz] at h2, mem_filter.mpr ⟨mem_univ _,
            h1⟩⟩
        have := (card_le_card hsub).trans_eq (card_erase_of_mem hz)
        have : 1 ≤ #(compatSet g r fJ i k) := card_pos.mpr ⟨z, hz⟩
        change 1 ≤ #(compatSet g r fJ i k) - _; omega
      exact ((by simp : #(badK fK x) = ∑ _k ∈ badK fK x, 1).trans_le
        (Finset.sum_le_sum hterm)).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hx.2)
  let Xs := Finset.univ.filter fun X : Finset (Fin t) ↦ (t : ℝ) ^ (1 - ε) ≤ (#X : ℝ)
  let Bs := Finset.univ.filter fun B : Finset (Fin n) ↦ #B ≤ 8 * t ^ 2
  let Piece : Finset (Fin t) × Finset (Fin n) → Finset (Fin n → Fin t) := fun p ↦
    Bad.filter fun fK ↦ allowedColorsI g r fJ fK i = p.1 ∧ (p.1).biUnion (badK fK) = p.2
  have hcov : Bad ⊆ (Xs ×ˢ Bs).biUnion Piece := fun fK hfK ↦ by
    let X := allowedColorsI g r fJ fK i; let B := X.biUnion (badK fK)
    have hB_le : #B ≤ 8 * t ^ 2 := card_biUnion_le.trans <|
      (Finset.sum_le_sum fun x hx ↦ hbadK_le fK x hx).trans <| by
        rw [Finset.sum_const,
          smul_eq_mul]; nlinarith [(card_le_univ X).trans_eq (Fintype.card_fin t)]
    exact mem_biUnion.mpr ⟨(X, B), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hfK).2⟩, mem_filter.mpr ⟨mem_univ _, hB_le⟩⟩, mem_filter.mpr ⟨hfK, rfl, rfl⟩⟩
  have hpiece_le : ∀ p ∈ Xs ×ˢ Bs, (#(Piece p) : ℝ) ≤ (t : ℝ) ^ ((1 - 59 / 100 * ε) * (n : ℝ)) :=
    fun ⟨X, B⟩ hp ↦ by
      have hX := (mem_filter.mp (mem_product.mp hp).1).2
      have hB : #B ≤ 8 * t ^ 2 := (mem_filter.mp (mem_product.mp hp).2).2
      let Y : Fin n → Finset (Fin t) := fun k ↦
        Finset.univ.filter fun y : Fin t ↦ ∀ x ∈ X, ∀ z ∈ compatSet g r fJ i k, g x y z = true
      have hsubP : Piece (X, B) ⊆ Finset.univ.filter fun fK : Fin n → Fin t ↦
          ∀ k ∈ Finset.univ \ B, fK k ∈ Y k := fun fK hfK ↦
        mem_filter.mpr ⟨mem_univ _, fun k hk ↦ mem_filter.mpr ⟨mem_univ _, fun x hx z hz ↦ by
          by_contra hne; have hB_eq : X.biUnion (badK fK) = B := (mem_filter.mp hfK).2.2
          apply (mem_sdiff.mp hk).2; rw [← hB_eq]
          exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, z, hz,
            Bool.eq_false_iff.mpr hne⟩⟩⟩⟩
      have hY_lt : ∀ k ∈ G \ B, (#(Y k) : ℝ) ≤ (t : ℝ) ^ (1 - ε) := fun k hk ↦ by
        by_contra hnot; push Not at hnot
        obtain ⟨x, hx, y, hy, z, hz, hf⟩ := hg X (Y k) (compatSet g r fJ i k) hX hnot.le
          (mem_filter.mp (mem_sdiff.mp hk).1).2
        have := (mem_filter.mp hy).2 x hx z hz; simp [hf] at this
      have hGB_le : 59 * n ≤ 100 * #(G \ B) := by
        have := card_sdiff_add_card_inter G B
        have := card_le_card (inter_subset_right : G ∩ B ⊆ B); omega
      have hcard_prod : (#(Piece (X, B)) : ℝ) ≤
          (∏ k ∈ Finset.univ \ B, (#(Y k) : ℝ)) * (t : ℝ) ^ (n - #(Finset.univ \ B)) := by
        have h1 := (card_le_card hsubP).trans_eq (card_filter_forall_mem (Finset.univ \ B) Y)
        simp only [Fintype.card_fin] at h1; exact_mod_cast h1
      have hprod_le : ∏ k ∈ Finset.univ \ B, (#(Y k) : ℝ) ≤
          ∏ k ∈ Finset.univ \ B, (if k ∈ G \ B then (t : ℝ) ^ (1 - ε) else (t : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦ by
          split_ifs with hkGB
          · exact hY_lt k hkGB
          · exact_mod_cast (card_le_univ (Y k)).trans (by simp)
      have hprod_eval : (∏ k ∈ Finset.univ \ B, if k ∈ G \ B then (t : ℝ) ^ (1 - ε) else (t : ℝ))
          * (t : ℝ) ^ (n - #(Finset.univ \ B)) = (t : ℝ) ^ ((n : ℝ) - ε * (#(G \ B) : ℝ)) := by
        have hsub : G \ B ⊆ Finset.univ \ B := sdiff_subset_sdiff (subset_univ G) Subset.rfl
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.prod_const, Finset.prod_const, show ((Finset.univ \ B).filter fun k ↦ k ∉ G \ B)
            = (Finset.univ \ B) \ (G \ B) by ext; simp, card_sdiff_of_subset hsub,
          ← Real.rpow_natCast ((t : ℝ) ^ (1 - ε)), ← Real.rpow_natCast (t : ℝ),
          ← Real.rpow_natCast (t : ℝ), ← Real.rpow_mul htpos.le, ← Real.rpow_add htpos,
          ← Real.rpow_add htpos]; congr 1; rw [Nat.cast_sub (card_le_card hsub),
          Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin n))]; ring
      refine (hcard_prod.trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))).trans
        (hprod_eval ▸ Real.rpow_le_rpow_of_exponent_le ht1.le ?_)
      have : (59 : ℝ) * (n : ℝ) ≤ 100 * (#(G \ B) : ℝ) := (by exact_mod_cast hGB_le); nlinarith
  let Sn : ℕ := (Finset.range (8 * t ^ 2 + 1)).sum fun s ↦ n.choose s
  have hcomb_le : (2 : ℝ) ^ t * (Sn : ℝ) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 12) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast sum_choose_range_le (n := n) (k := 8 * t ^ 2))
      (by positivity)).trans hn_exp
  have hBad_card : (#Bad : ℝ) ≤ (2 : ℝ) ^ t * (Sn : ℝ) * (t : ℝ) ^ ((1 - 59 / 100 * ε) * n) :=
    calc (#Bad : ℝ) ≤ ∑ p ∈ Xs ×ˢ Bs, (#(Piece p) : ℝ) := by
          exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _p ∈ Xs ×ˢ Bs, (t : ℝ) ^ ((1 - 59 / 100 * ε) * (n : ℝ)) :=
          Finset.sum_le_sum hpiece_le
      _ = (#Xs : ℝ) * (#Bs : ℝ) * (t : ℝ) ^ ((1 - 59 / 100 * ε) * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      _ ≤ (2 : ℝ) ^ t * (Sn : ℝ) * (t : ℝ) ^ ((1 - 59 / 100 * ε) * (n : ℝ)) := by
          gcongr
          · exact_mod_cast (card_le_univ Xs).trans_eq (by simp)
          · exact_mod_cast (card_filter_card_le (n := n) (k := 8 * t ^ 2)).le
  have hpow_comb : (2 : ℝ) ^ t * (Sn : ℝ) * (t : ℝ) ^ ((1 - 59 / 100 * ε) * (n : ℝ)) ≤
      (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right hcomb_le (Real.rpow_nonneg htpos.le _)).trans (by
      rw [← Real.rpow_add htpos]; exact Real.rpow_le_rpow_of_exponent_le ht1.le (by nlinarith))
  have h8t_le_sq : 8 * t ≤ 8 * t ^ 2 := by nlinarith
  have hchoose_le_Sn : (n.choose (8 * t) : ℝ) ≤ (Sn : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun s ↦ n.choose s) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr (by omega))
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ t * (n.choose (8 * t) : ℝ) := by
    have h1c : (1 : ℝ) ≤ (n.choose (8 * t) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by nlinarith)
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num); nlinarith
  have hcomb_choose : (2 : ℝ) ^ t * (n.choose (8 * t) : ℝ) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 12) :=
    (mul_le_mul_of_nonneg_left hchoose_le_Sn (by positivity)).trans hcomb_le
  refine ⟨(hBad_card.trans hpow_comb).trans <| (by ring : (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) =
    1 * _).trans_le (mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg htpos.le _)),
    (mul_le_mul_of_nonneg_right hcomb_choose (Real.rpow_nonneg htpos.le _)).trans ?_⟩
  rw [← Real.rpow_add htpos]; exact Real.rpow_le_rpow_of_exponent_le ht1.le (by nlinarith)

private lemma rpow_seven_eighths (s : ℕ) :
    ((s ^ 8 : ℕ) : ℝ) ^ (1 - (1 / 8 : ℝ)) = (s ^ 7 : ℕ) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (s : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg s),
    show (↑(8 : ℕ) : ℝ) * (1 - 1 / 8) = (↑(7 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Nat.cast_pow]
private lemma allowedColorsI_zero {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool)
    (fK : Fin n → Fin t) (i : Fin n) (c : Fin t) : c ∈ allowedColorsI g 0 Fin.elim0 fK i ↔
      ∑ k : Fin n, #(Finset.univ.filter fun z : Fin t ↦ g c (fK k) z = false) ≤ 8 * t := by
  rw [allowedColorsI_def, mem_filter, and_iff_right (mem_univ _)]
  refine iff_of_eq (congrArg (· ≤ 8 * t) (Finset.sum_congr rfl fun k _ ↦ ?_))
  have h0 : extCount g 0 Fin.elim0 i k = t := by
    rw [extCount_def, Finset.filter_true_of_mem fun _ _ j ↦ j.elim0]; simp
  have h1 : ∀ z : Fin t, ((∀ j : Fin 0, g (((Fin.elim0 : Fin 0 → (Fin n → Fin t) ×
      (Fin n → Fin t)) j).1 i) (((Fin.elim0 : Fin 0 → (Fin n → Fin t) ×
      (Fin n → Fin t)) j).2 k) z = true) ∧ g c (fK k) z = true) ↔ g c (fK k) z = true :=
    fun _ ↦ ⟨(·.2), fun h ↦ ⟨fun j ↦ j.elim0, h⟩⟩
  have hc2 := (card_compl_add (Finset.univ.filter fun z : Fin t ↦ g c (fK k) z = true)).trans
    (Fintype.card_fin t)
  rw [show Finset.univ \ (Finset.univ.filter fun z : Fin t ↦ g c (fK k) z = true) =
    Finset.univ.filter fun z : Fin t ↦ g c (fK k) z =
      false by ext z; cases g c (fK k) z <;> simp] at hc2
  rw [h0, Finset.filter_congr fun z _ ↦ h1 z]; omega
private lemma pow_eight_le_two_pow (s : ℕ) (hs : 44 ≤ s) : s ^ 8 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => exact (Nat.pow_le_pow_left (by decide : 44 ^ 2 ≤ 2 ^ 11) 4).trans_eq (by ring)
  | succ k hk ih =>
    have h1 : 12 ^ 8 * (k + 1) ^ 8 ≤ 12 ^ 8 * (2 * k ^ 8) := calc
      12 ^ 8 * (k + 1) ^ 8 = (12 * (k + 1)) ^ 8 := by ring
      _ ≤ (13 * k) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      _ ≤ (2 * 12 ^ 8) * k ^ 8 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num)
      _ = 12 ^ 8 * (2 * k ^ 8) := by ring
    have := Nat.le_of_mul_le_mul_left h1 (by positivity : 0 < 12 ^ 8); rw [pow_succ' 2 k]; omega
private lemma exists_table_counterexample (s : ℕ) (hs44 : 44 ≤ s) :
    let t := s ^ 8; let M := s ^ 12
    ∃ g : Fin t → Fin t → Fin t → Bool,
      #(Finset.univ.filter fun e : Fin t × Fin t × Fin t ↦ g e.1 e.2.1 e.2.2 = false) < 4 * M ∧
      HasNoBlueTripartite (1 / 8) g := by classical
  let t := s ^ 8; let M := s ^ 12; let m := s ^ 7; have hspos : 1 ≤ s := (by omega)
  have htpos : 1 ≤ t := Nat.one_le_pow 8 s hspos; have hM_pos : 1 ≤ M := Nat.one_le_pow 12 s hspos
  have : NeZero M := ⟨by omega⟩; let E := Fin t × Fin t × Fin t
  have hE : Fintype.card E = t ^ 3 := by simp [E, Fintype.card_prod]; ring
  let Rtot : (E → Fin M) → ℕ := fun ω ↦ #(Finset.univ.filter fun e : E ↦ ω e = 0)
  have hsumR : ∑ ω : E → Fin M, Rtot ω = t ^ 3 * M ^ (t ^ 3 - 1) := by
    simp only [Rtot, card_filter]; rw [Finset.sum_comm]
    have hin : ∀ e₀ : E, ∑ ω : E → Fin M, (if ω e₀ = 0 then 1 else 0) = M ^ (t ^ 3 - 1) := by
      intro e₀; rw [← card_filter, show (Finset.univ.filter fun ω : E → Fin M ↦ ω e₀ = 0) =
        Finset.univ.filter fun ω : E → Fin M ↦ ∀ e ∈ ({e₀} : Finset E),
          ω e ∈ ({0} : Finset (Fin M)) by ext; simp, card_filter_forall_mem, hE]; simp
    simp [hin, hE]
  let Bad1 := (Finset.univ : Finset (E → Fin M)).filter fun ω ↦ 4 * t ^ 3 ≤ M * Rtot ω
  have hBad1_le : 4 * #Bad1 ≤ M ^ (t ^ 3) := by
    have h1 : #Bad1 * (4 * t ^ 3) ≤ M * ∑ ω : E → Fin M, Rtot ω :=
      ((by simp : #Bad1 * (4 * t ^ 3) = ∑ _ω ∈ Bad1, (4 * t ^ 3)).trans_le (Finset.sum_le_sum
        fun ω hω ↦ (mem_filter.mp hω).2)).trans ((Finset.sum_le_univ_sum_of_nonneg
        fun _ ↦ Nat.zero_le _).trans_eq (by rw [← Finset.mul_sum]))
    exact Nat.le_of_mul_le_mul_right (calc (4 * #Bad1) * t ^ 3 = #Bad1 * (4 * t ^ 3) := by ring
      _ ≤ M * (t ^ 3 * M ^ (t ^ 3 - 1)) := hsumR ▸ h1
      _ = M ^ (t ^ 3) * t ^ 3 := by rw [mul_left_comm, mul_comm M, ← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_pow 3 t htpos)]; ring) (Nat.pow_pos htpos)
  let P := (Finset.univ : Finset (Fin t)).powersetCard m; let trips := P ×ˢ P ×ˢ P
  let Bad2 := (Finset.univ : Finset (E → Fin M)).filter fun ω ↦
    ∃ p ∈ trips, ∀ x ∈ p.1, ∀ y ∈ p.2.1, ∀ z ∈ p.2.2, ω (x, y, z) ≠ 0
  have hm3_le : m ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_right hspos (by decide)) 3
  have hBad2_lt : 4 * #Bad2 < M ^ (t ^ 3) := by
    have hcov2 : Bad2 ⊆ trips.biUnion fun p ↦ (Finset.univ : Finset (E → Fin M)).filter fun ω ↦
        ∀ x ∈ p.1, ∀ y ∈ p.2.1, ∀ z ∈ p.2.2, ω (x, y, z) ≠ 0 := fun _ h ↦
      let ⟨p, hp, h1⟩ := (mem_filter.mp h).2
      mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
    have hpiece : ∀ p ∈ trips, #((Finset.univ : Finset (E → Fin M)).filter fun ω ↦
          ∀ x ∈ p.1, ∀ y ∈ p.2.1, ∀ z ∈ p.2.2, ω (x, y, z) ≠ 0) =
        (M - 1) ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3) := fun ⟨X, Y, Z⟩ hp ↦ by
      have ⟨hX, hYZ⟩ := mem_product.mp hp; have ⟨hY, hZ⟩ := mem_product.mp hYZ
      have hBc : #(X ×ˢ (Y ×ˢ Z)) = m ^ 3 := by simp only [card_product,
        (mem_powersetCard.mp hX).2, (mem_powersetCard.mp hY).2, (mem_powersetCard.mp hZ).2]; ring
      rw [show (Finset.univ : Finset (E → Fin M)).filter (fun ω ↦
            ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ω (x, y, z) ≠ 0) = Finset.univ.filter fun ω : E → Fin M ↦
            ∀ e ∈ X ×ˢ (Y ×ˢ Z), ω e ∈ Finset.univ.erase (0 : Fin M) by
        ext ω; simp only [mem_filter, mem_univ, true_and, mem_product, mem_erase, and_true]
        exact ⟨fun h ⟨x, y, z⟩ ⟨hx, hy, hz⟩ ↦ h x hx y hy z hz,
          fun h x hx y hy z hz ↦ h (x, y, z) ⟨hx, hy, hz⟩⟩, card_filter_forall_mem,
        Finset.prod_const, card_erase_of_mem (mem_univ (0 : Fin M)), card_univ, Fintype.card_fin,
        hE, hBc]
    have hsum2 : #Bad2 ≤ #trips * ((M - 1) ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3)) :=
      (card_le_card hcov2).trans (card_biUnion_le.trans (by
        rw [Finset.sum_congr rfl hpiece, Finset.sum_const, smul_eq_mul]))
    have htrips_le : #trips ≤ t ^ (3 * m) :=
      (by simp only [trips, P, card_product, card_powersetCard, card_univ, Fintype.card_fin] :
        #trips = t.choose m * (t.choose m * t.choose m)).symm ▸
        ((Nat.pow_le_pow_left (Nat.choose_le_pow t m) 3).trans_eq' (by ring)).trans_eq
          (by rw [← pow_mul]; ring_nf)
    have hbern : 2 * (M - 1) ^ M ≤ M ^ M := by
      let a := M - 1; have ha : M = a + 1 := (by omega); change 2 * a ^ M ≤ M ^ M
      have hsum : ∑ m ∈ ({a, a + 1} : Finset ℕ), a ^ m * 1 ^ (a + 1 - m) * ↑((a + 1).choose m) ≤
          (a + 1) ^ (a + 1) :=
        (Finset.sum_le_sum_of_subset fun x hx ↦ by
          simp only [mem_insert, mem_singleton, mem_range] at hx ⊢; omega).trans_eq
          (add_pow a 1 (a + 1)).symm
      rw [Finset.sum_pair (by omega), Nat.choose_self, Nat.choose_succ_self_right a,
        Nat.add_sub_self_left a 1, Nat.sub_self, ← ha] at hsum
      simp only [one_pow, mul_one, pow_one] at hsum
      have hle : a ^ a * a ≤ a ^ a * M := ha ▸ Nat.mul_le_mul_left (a ^ a) (Nat.le_succ a)
      have hpow : a ^ M = a ^ a * a := by rw [ha, pow_succ]
      omega
    have hpowM : 2 ^ (s ^ 9) * (M - 1) ^ (m ^ 3) ≤ M ^ (m ^ 3) := by
      rw [show m ^ 3 = M * s ^ 9 by dsimp [m, M]; ring, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hbern (s ^ 9)
    have hexp_lt : 4 * t ^ (3 * m) < 2 ^ (s ^ 9) := by
      have h2 : 4 * t ^ (3 * m) ≤ 2 ^ (3 * s ^ 8 + 2) := by
        rw [pow_add, show 2 ^ 2 = 4 by rfl, mul_comm _ 4]
        exact Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_left (pow_eight_le_two_pow s hs44) _).trans_eq
          (by rw [← pow_mul]; congr 1; dsimp [m]; ring))
      have : 1 ≤ s ^ 8 := Nat.one_le_pow 8 s hspos
      exact h2.trans_lt (Nat.pow_lt_pow_right (by omega)
        (by rw [show s ^ 9 = s * s ^ 8 by ring]; nlinarith))
    have h2M : 2 ≤ M := (by omega : 2 ≤ s).trans (Nat.le_self_pow (by decide) s)
    have hpos1 : 0 < (M - 1) ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3) :=
      Nat.mul_pos (Nat.pow_pos (by omega : 0 < M - 1)) (Nat.pow_pos hM_pos)
    calc 4 * #Bad2 ≤ 4 * t ^ (3 * m) * ((M - 1) ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3)) := by
          have := Nat.mul_le_mul_right ((M - 1) ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3)) htrips_le
          linarith [Nat.mul_le_mul_left 4 hsum2]
      _ < 2 ^ (s ^ 9) * ((M - 1) ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3)) :=
          Nat.mul_lt_mul_of_pos_right hexp_lt hpos1
      _ = (2 ^ (s ^ 9) * (M - 1) ^ (m ^ 3)) * M ^ (t ^ 3 - m ^ 3) := by ring
      _ ≤ M ^ (m ^ 3) * M ^ (t ^ 3 - m ^ 3) := Nat.mul_le_mul_right _ hpowM
      _ = M ^ (t ^ 3) := by rw [← pow_add, Nat.add_sub_of_le hm3_le]
  have hnot_all : #(Bad1 ∪ Bad2) < Fintype.card (E → Fin M) := by
    have := card_union_le Bad1 Bad2; have : #(Bad1 ∪ Bad2) < M ^ (t ^ 3) := (by omega)
    simpa [Fintype.card_fun, hE] using this
  obtain ⟨ω, hω⟩ : ∃ ω : E → Fin M, ω ∉ Bad1 ∪ Bad2 := by
    by_contra hall; push Not at hall; exact hnot_all.not_ge (card_le_card fun ω _ ↦ hall ω)
  let g : Fin t → Fin t → Fin t → Bool := fun x y z ↦ decide (ω (x, y, z) ≠ 0)
  have hg_red : #(Finset.univ.filter fun e : E ↦ g e.1 e.2.1 e.2.2 = false) < 4 * M := by
    have hR : Rtot ω < 4 * M := Nat.lt_of_mul_lt_mul_left ((lt_of_not_ge fun hm ↦
      hω (mem_union_left _ (mem_filter.mpr ⟨mem_univ ω, hm⟩))).trans_eq (by dsimp [t, M]; ring))
    convert hR using 1; congr 1; ext ⟨x, y, z⟩; simp [g]
  refine ⟨g, hg_red, fun X Y Z hX hY hZ ↦ ?_⟩; rw [rpow_seven_eighths s] at hX hY hZ
  obtain ⟨X', hX'sub, hX'c⟩ := exists_subset_card_eq (by exact_mod_cast hX : m ≤ #X)
  obtain ⟨Y', hY'sub, hY'c⟩ := exists_subset_card_eq (by exact_mod_cast hY : m ≤ #Y)
  obtain ⟨Z', hZ'sub, hZ'c⟩ := exists_subset_card_eq (by exact_mod_cast hZ : m ≤ #Z)
  by_contra hno; push Not at hno
  apply hω (mem_union_right _ (mem_filter.mpr ⟨mem_univ ω, ⟨(X', Y', Z'), mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, hX'c⟩, mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, hY'c⟩, mem_powersetCard.mpr ⟨subset_univ _, hZ'c⟩⟩⟩,
    fun x hx y hy z hz ↦ ?_⟩⟩))
  have := hno x (hX'sub hx) y (hY'sub hy) z (hZ'sub hz); cases hval : g x y z <;> simp_all [g]

/-- Sharpness example showing that a linear hypothesis `32 * t ≤ n` is insufficient for the
Claim 2 bound (`card_bad_f_jr_K_le`, which uses the quadratic regime `32 * t ^ 2 ≤ n` implied by
`t = n ^ ε`): at `ε = 1 / 8`, for arbitrarily large `t = s ^ 8` and `n = 32 * t`, there exists `g`
satisfying `HasNoBlueTripartite (1 / 8) g` with more than `t ^ ((1 - ε / 4) * n)` bad functions
`fK : Fin n → Fin t`. -/
theorem exists_counterexample_claim_jr_linear_n :
    ∃ (ε : ℝ), 0 < ε ∧ ε < 1 / 4 ∧ ∀ t₀ : ℕ, ∃ t ≥ t₀, 1 ≤ t ∧
      ∃ g : Fin t → Fin t → Fin t → Bool, HasNoBlueTripartite ε g ∧
        ∀ i : Fin (32 * t),
          (t : ℝ) ^ ((1 - 8 * (ε / 50)) * ((32 * t : ℕ) : ℝ)) ≤
            ∏ k : Fin (32 * t), (extCount g 0 Fin.elim0 i k : ℝ) ∧
          (t : ℝ) ^ ((1 - ε / 4) * ((32 * t : ℕ) : ℝ)) <
            (#(Finset.univ.filter fun fK : Fin (32 * t) → Fin t ↦
              (t : ℝ) ^ (1 - ε) ≤ (#(allowedColorsI g 0 Fin.elim0 fK i) : ℝ)) : ℝ) := by
  classical
  refine ⟨1 / 8, by norm_num, by norm_num, fun t₀ ↦ ?_⟩
  let s := max 44 t₀; have hs44 : 44 ≤ s := le_max_left _ _; let t := s ^ 8; let n := 32 * t
  let M := s ^ 12; let m := s ^ 7; have hspos : 1 ≤ s := (by omega)
  have htpos_N : 1 ≤ t := Nat.one_le_pow 8 s hspos; have ht1 : (1 : ℝ) ≤ t :=
    Nat.one_le_cast.mpr htpos_N
  obtain ⟨g, hRtot, hg_prop⟩ := exists_table_counterexample s hs44
  let R := #(Finset.univ.filter fun e : Fin t × Fin t × Fin t ↦ g e.1 e.2.1 e.2.2 = false)
  let redC := fun c y : Fin t ↦ #(Finset.univ.filter fun z : Fin t ↦ g c y z = false)
  have hprod0 : ∀ i : Fin n, (t : ℝ) ^ ((1 - 8 * ((1 / 8 : ℝ) / 50)) * (n : ℝ)) ≤
      ∏ k : Fin n, (extCount g 0 Fin.elim0 i k : ℝ) := fun i ↦ by
    have heq : ∀ k : Fin n, extCount g 0 Fin.elim0 i k = t := fun k ↦ by
      rw [extCount_def, Finset.filter_true_of_mem fun _ _ j ↦ j.elim0]; simp [t]
    simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast (t : ℝ) n]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by nlinarith)
  have hsum_all : ∑ fK : Fin n → Fin t, ∑ c : Fin t, ∑ k : Fin n, redC c (fK k) =
      n * t ^ (n - 1) * R := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hin : ∀ c : Fin t, ∀ k : Fin n,
        ∑ fK : Fin n → Fin t, redC c (fK k) = t ^ (n - 1) * ∑ y : Fin t, redC c y := fun c k ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun fK : Fin n → Fin t ↦ fK k) fun _ _ ↦ mem_univ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl fun fK hfK ↦ by rw [(mem_filter.mp hfK).2], Finset.sum_const,
        smul_eq_mul, show (Finset.univ.filter fun fK : Fin n → Fin t ↦ fK k = y) =
          Finset.univ.filter fun fK : Fin n → Fin t ↦ ∀ k' ∈ ({k} : Finset (Fin n)),
            fK k' ∈ ({y} : Finset (Fin t)) by ext; simp, card_filter_forall_mem,
        Fintype.card_fin, Fintype.card_fin]; simp [t]
    simp_rw [hin, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    have hR : ∑ c : Fin t, ∑ y : Fin t, redC c y = R := by
      dsimp [R, redC]; simp only [card_filter, Fintype.sum_prod_type]
    rw [hR]; ring
  have hgt_bound : ∀ i : Fin n, t ^ (31 * t) < #(Finset.univ.filter fun fK : Fin n → Fin t ↦
      (t : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤ (#(allowedColorsI g 0 Fin.elim0 fK i) : ℝ)) := fun i ↦ by
    let Good := Finset.univ.filter fun fK : Fin n → Fin t ↦
      (t : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤ (#(allowedColorsI g 0 Fin.elim0 fK i) : ℝ)
    have hbad : ∀ fK ∈ Finset.univ \ Good, 4 * t ^ 2 ≤ ∑ c : Fin t, ∑ k : Fin n,
        redC c (fK k) := fun fK hfK ↦ by
      let C := allowedColorsI g 0 Fin.elim0 fK i
      have hClt : #C < m := by
        have hnot : ¬ ((t : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤ (#C : ℝ)) :=
          fun h ↦ (mem_sdiff.mp hfK).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        exact_mod_cast (lt_of_not_ge hnot).trans_eq (rpow_seven_eighths s)
      have hCompl_ge : t ≤ 2 * #(Finset.univ \ C) := by
        have : 2 * m ≤ t := (Nat.mul_le_mul_right _ (by omega : 2 ≤ s)).trans_eq
          (by dsimp [m, t]; rw [← pow_succ'])
        have := (card_compl_add C).trans (Fintype.card_fin t); omega
      have hterm : ∀ c ∈ Finset.univ \ C, 8 * t + 1 ≤ ∑ k : Fin n, redC c (fK k) := fun c hc ↦ by
        have hnot := (mem_sdiff.mp hc).2; dsimp [C] at hnot; rw [allowedColorsI_zero] at hnot
        exact Nat.lt_of_not_le hnot
      have h1 : #(Finset.univ \ C) * (8 * t + 1) ≤ ∑ c : Fin t, ∑ k : Fin n, redC c (fK k) :=
        (by simp : #(Finset.univ \ C) * (8 * t + 1) = ∑ _c ∈ Finset.univ \ C, (8 * t + 1)).symm ▸
          (Finset.sum_le_sum hterm).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      nlinarith
    have h1 : #(Finset.univ \ Good) * (4 * t ^ 2) ≤ n * t ^ (n - 1) * R :=
      hsum_all ▸ ((by simp : #(Finset.univ \ Good) * (4 * t ^ 2) = ∑ _fK ∈ Finset.univ \ Good,
        (4 * t ^ 2)).trans_le (Finset.sum_le_sum hbad)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    have h3 : 2 * #(Finset.univ \ Good) * (4 * t ^ 2) < t ^ n * (4 * t ^ 2) := by
      have hn1 : 1 ≤ n := (by omega)
      have hlt_s : 2 * 32 * 4 * M < 4 * t ^ 2 :=
        (Nat.mul_lt_mul_of_pos_right (by nlinarith [show 44 ^ 2 ≤ s ^ 2 by nlinarith] :
          256 < 4 * s ^ 4) (Nat.pow_pos (by omega))).trans_eq (by dsimp [t]; ring)
      have hmulR : n * t ^ (n - 1) * R < n * t ^ (n - 1) * (4 * M) :=
        Nat.mul_lt_mul_of_pos_left hRtot (by positivity)
      calc 2 * #(Finset.univ \ Good) * (4 * t ^ 2)
          < 2 * (n * t ^ (n - 1) * (4 * M)) := by nlinarith
        _ = t ^ (n - 1) * t * (2 * 32 * 4 * M) := by dsimp [n]; ring
        _ < t ^ (n - 1) * t * (4 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_s (by positivity)
        _ = t ^ n * (4 * t ^ 2) := by rw [← pow_succ, Nat.sub_add_cancel hn1]
    have hcompl_lt : 2 * #(Finset.univ \ Good) < t ^ n := Nat.lt_of_mul_lt_mul_right h3
    have hGood_c : #Good + #(Finset.univ \ Good) = t ^ n :=
      (card_compl_add Good).trans (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    have ht2 : 2 < t ^ t := ((by omega : 2 < 2 ^ 2).trans_le ((Nat.pow_le_pow_left
      ((by omega : 2 ≤ s).trans (Nat.le_self_pow (by decide) s)) 2).trans
      (Nat.pow_le_pow_right htpos_N ((by omega : 2 ≤ s).trans (Nat.le_self_pow (by decide) s)))))
    have hpow_lt : 2 * t ^ (31 * t) < t ^ n := by
      rw [show n = 31 * t + t by omega, pow_add, mul_comm 2]
      exact Nat.mul_lt_mul_of_pos_left ht2 (by positivity)
    exact Nat.lt_of_mul_lt_mul_left (hpow_lt.trans (by omega : t ^ n < 2 * #Good))
  refine ⟨t, (le_max_right 44 t₀).trans (Nat.le_self_pow (by decide) s), htpos_N, g, hg_prop,
    fun i ↦ ⟨hprod0 i, ?_⟩⟩
  refine lt_of_eq_of_lt ?_ (Nat.cast_lt.mpr (hgt_bound i) : ((t ^ (31 * t) : ℕ) : ℝ) < _)
  change (t : ℝ) ^ ((1 - 1 / 8 / 4 : ℝ) * ((32 * t : ℕ) : ℝ)) = ((t ^ (31 * t) : ℕ) : ℝ)
  rw [show ((t ^ (31 * t) : ℕ) : ℝ) = (t : ℝ) ^ ((31 * t : ℕ) : ℝ) by
    rw [Nat.cast_pow, Real.rpow_natCast]]; congr 1; push_cast; ring

/-! ## Section 4: Claim 1 (`claim:slow`) -/

/-- Claim 1: under `HasNoBlueTripartite ε g`, `4 ≤ t ^ (3 * ε / 20)`,
`32 * t ^ 2 ≤ n`, `2 ^ t * (n + 1) ^ (8 * t ^ 2) ≤ t ^ (ε * n / 12)`, and
`extProd g r fJ ≥ t ^ ((1 - 2 * (ε / 50)) * n ^ 2)`, at most `t ^ ((2 - 5 * (ε / 50)) * n)`
step colorings `fjr` are slow. -/
theorem card_slow_step_le {t n r : ℕ} {ε : ℝ} {g : Fin t → Fin t → Fin t → Bool}
    {fJ : Fin r → (Fin n → Fin t) × (Fin n → Fin t)}
    (hε0 : 0 < ε) (ht : (4 : ℝ) ≤ (t : ℝ) ^ (3 * ε / 20)) (hn : 32 * t ^ 2 ≤ n)
    (hn_exp : (2 : ℝ) ^ t * ((n + 1 : ℕ) : ℝ) ^ (8 * t ^ 2) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 12))
    (hg : HasNoBlueTripartite ε g)
    (hP : (t : ℝ) ^ ((1 - 2 * (ε / 50)) * (n : ℝ) ^ 2) ≤ (extProd g r fJ : ℝ)) :
    (#(Finset.univ.filter fun fjr : (Fin n → Fin t) × (Fin n → Fin t) ↦
        extSum g r fJ - extSum g (r + 1) (Fin.snoc fJ fjr) ≤ 2 * n * t) : ℝ) ≤
      (t : ℝ) ^ ((2 - 5 * (ε / 50)) * (n : ℝ)) := by classical
  have ht2 : 2 ≤ t := two_le_of_four_le_rpow hε0 ht
  have hn1 : 1 ≤ n := (by nlinarith); have htpos : (0 : ℝ) < t := (by positivity)
  have ht1 : (1 : ℝ) < t := Nat.one_lt_cast.mpr (by omega)
  let Slow := Finset.univ.filter fun fjr : (Fin n → Fin t) × (Fin n → Fin t) ↦
    extSum g r fJ - extSum g (r + 1) (Fin.snoc fJ fjr) ≤ 2 * n * t
  let I₂ := Finset.univ.filter fun i : Fin n ↦
    (t : ℝ) ^ ((1 - 8 * (ε / 50)) * (n : ℝ)) ≤ ∏ k : Fin n, (extCount g r fJ i k : ℝ)
  have hI₂_ge : 3 * n ≤ 4 * #I₂ := by
    let B := (t : ℝ) ^ n
    have hprodB : B ^ ((1 - 2 * (ε / 50)) * (n : ℝ)) ≤
        ∏ i : Fin n, ∏ k : Fin n, (extCount g r fJ i k : ℝ) := by
      have hB : B ^ ((1 - 2 * (ε / 50)) * (n : ℝ)) =
          (t : ℝ) ^ ((1 - 2 * (ε / 50)) * (n : ℝ) ^ 2) := by
        dsimp [B]; rw [← Real.rpow_natCast (t : ℝ) n, ← Real.rpow_mul htpos.le]; congr 1; ring
      rw [← hB, extProd_def, Nat.cast_prod] at hP
      exact hP.trans_eq (Finset.prod_congr rfl fun _ _ ↦ Nat.cast_prod _ _)
    have hG_eq : I₂ = Finset.univ.filter fun i : Fin n ↦
        B ^ (1 - 8 * (ε / 50)) ≤ ∏ k : Fin n, (extCount g r fJ i k : ℝ) := by
      ext i; simp only [I₂, mem_filter, mem_univ, true_and, B]
      rw [← Real.rpow_natCast (t : ℝ) n, ← Real.rpow_mul htpos.le, mul_comm (n : ℝ)]
    have hlt := markov_prod_card hn1 (one_lt_pow₀ ht1 (by omega))
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (fun i ↦ (Finset.prod_le_prod₀
        (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦ (by exact_mod_cast extCount_le_t g r fJ i k :
          (extCount g r fJ i k : ℝ) ≤ t)).trans_eq (by simp))
      (2 * (ε / 50)) (8 * (ε / 50)) (by positivity) hprodB
    rw [← hG_eq] at hlt; have : 0 < (ε / 50 : ℝ) := (by positivity)
    have h4lt : 4 * #(Finset.univ \ I₂) < n := by
      exact_mod_cast (by nlinarith : (4 : ℝ) * (#(Finset.univ \ I₂) : ℝ) < (n : ℝ))
    have hc := (card_compl_add I₂).trans (Fintype.card_fin n); omega
  let m' := (n + 1) / 2
  have hm'_le : m' ≤ n := (by omega); have hm'_ge : n ≤ 2 * m' := (by omega)
  let Fiber : Finset (Fin n) → Finset ((Fin n → Fin t) × (Fin n → Fin t)) := fun I' ↦
    Finset.univ.filter fun fjr ↦ ∀ i ∈ I', fjr.1 i ∈ allowedColorsI g r fJ fjr.2 i
  have hcov : Slow ⊆ (I₂.powersetCard m').biUnion Fiber := fun fjr hfjr ↦ by
    let drop : Fin n → ℕ := fun i ↦
      ∑ k : Fin n, (extCount g r fJ i k - extCount g (r + 1) (Fin.snoc fJ fjr) i k)
    let I₁ := Finset.univ.filter fun i : Fin n ↦ drop i ≤ 8 * t
    have hI₁_ge : 3 * n ≤ 4 * #I₁ := by
      have hmul : #(Finset.univ \ I₁) * (8 * t + 1) ≤ 2 * n * t :=
        (card_sdiff_mul_le_sum drop (8 * t)).trans
          (extSum_sub_snoc_eq g r fJ fjr ▸ (mem_filter.mp hfjr).2)
      have hcompl := (card_compl_add I₁).trans (Fintype.card_fin n)
      have : 4 * #(Finset.univ \ I₁) < n := Nat.lt_of_mul_lt_mul_right (by
        have h4 := Nat.mul_le_mul_left 4 hmul; rw [← mul_assoc] at h4; nlinarith)
      omega
    have hinter_ge : m' ≤ #(I₁ ∩ I₂) := by
      have := card_union_add_card_inter I₁ I₂
      have := (card_le_univ (I₁ ∪ I₂)).trans_eq (Fintype.card_fin n); omega
    obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq hinter_ge
    exact mem_biUnion.mpr ⟨I', mem_powersetCard.mpr ⟨hI'sub.trans inter_subset_right, hI'card⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi ↦ (mem_allowedColorsI_iff g r fJ fjr i).mpr
        (mem_filter.mp ((hI'sub.trans inter_subset_left) hi)).2⟩⟩
  have hfiber_le : ∀ I' ∈ I₂.powersetCard m',
      (#(Fiber I') : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) := fun I' hI' ↦ by
    have hI'sub := (mem_powersetCard.mp hI').1; have hI'card := (mem_powersetCard.mp hI').2
    have hsumF : #(Fiber I') =
        ∑ fK : Fin n → Fin t, (∏ i ∈ I', #(allowedColorsI g r fJ fK i)) * t ^ (n - m') := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) fun _ _ ↦ mem_univ _]
      refine Finset.sum_congr rfl fun fK _ ↦ ?_
      have hfib_eq : #((Fiber I').filter fun fjr ↦ fjr.2 = fK) =
          #(Finset.univ.filter fun fI : Fin n → Fin t ↦
            ∀ i ∈ I', fI i ∈ allowedColorsI g r fJ fK i) := Finset.card_bij (fun fjr _ ↦ fjr.1)
          (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, fun i hi ↦
            (mem_filter.mp h).2 ▸ (mem_filter.mp (mem_filter.mp h).1).2 i hi⟩)
          (fun _ ha _ hb hEq ↦ Prod.ext hEq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
          (fun fI h ↦ ⟨(fI, fK), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp h).2⟩, rfl⟩, rfl⟩)
      rw [hfib_eq, card_filter_forall_mem, Fintype.card_fin, Fintype.card_fin, hI'card]
    let BadFor : Fin n → Finset (Fin n → Fin t) := fun i ↦ Finset.univ.filter fun fK ↦
      (t : ℝ) ^ (1 - ε) ≤ (#(allowedColorsI g r fJ fK i) : ℝ)
    let BadF := Finset.univ.filter fun fK : Fin n → Fin t ↦ ∃ i ∈ I', fK ∈ BadFor i
    let w : (Fin n → Fin t) → ℝ := fun fK ↦
      (∏ i ∈ I', (#(allowedColorsI g r fJ fK i) : ℝ)) * (t : ℝ) ^ (n - m')
    have hBadF_card : (#BadF : ℝ) ≤ (n : ℝ) * (t : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) :=
      calc (#BadF : ℝ) ≤ ∑ i ∈ I', (#(BadFor i) : ℝ) := by
            have hU : BadF ⊆ I'.biUnion BadFor := fun _ h ↦
              let ⟨i, hi, hic⟩ := (mem_filter.mp h).2; mem_biUnion.mpr ⟨i, hi, hic⟩
            exact_mod_cast (card_le_card hU).trans card_biUnion_le
        _ ≤ (#I' : ℝ) * (t : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := (Finset.sum_le_sum fun i hi ↦
            let hb := card_bad_f_jr_K_le hε0 ht2 hn hn_exp hg (mem_filter.mp (hI'sub hi)).2
            hb.1.trans hb.2).trans_eq (by simp)
        _ ≤ (n : ℝ) * (t : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hI'card ▸ hm'_le)) (by positivity)
    have hsplitF : (#(Fiber I') : ℝ) = (∑ fK ∈ BadF, w fK) + ∑ fK ∈ Finset.univ \ BadF, w fK := by
      rw [hsumF, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
        (subset_univ _)]; push_cast; rfl
    have hBadF_sum : ∑ fK ∈ BadF, w fK ≤ (n : ℝ) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) := by
      have htriv : ∀ fK : Fin n → Fin t, w fK ≤ (t : ℝ) ^ n := fun fK ↦ by
        have hpr : ∏ i ∈ I', (#(allowedColorsI g r fJ fK i) : ℝ) ≤ (t : ℝ) ^ m' :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
            (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin t) :
              (#(allowedColorsI g r fJ fK i) : ℝ) ≤ t)).trans_eq (by simp [hI'card])
        exact (mul_le_mul_of_nonneg_right hpr (pow_nonneg htpos.le _)).trans_eq
          (by rw [← pow_add, Nat.add_sub_of_le hm'_le])
      calc _ ≤ (#BadF : ℝ) * (t : ℝ) ^ n :=
        (Finset.sum_le_sum fun fK _ ↦ htriv fK).trans_eq (by simp)
        _ ≤ ((n : ℝ) * (t : ℝ) ^ ((1 - ε / 4) * (n : ℝ))) * (t : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hBadF_card (by positivity)
        _ = (n : ℝ) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_natCast (t : ℝ) n, ← Real.rpow_add htpos]; congr 2; ring
    have hGoodF_sum : ∑ fK ∈ Finset.univ \ BadF, w fK ≤ (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) := by
      have htermG : ∀ fK ∈ Finset.univ \ BadF, w fK ≤ (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) :=
        fun fK hfK ↦ by
          have hlt : ∀ i ∈ I', (#(allowedColorsI g r fJ fK i) : ℝ) < (t : ℝ) ^ (1 - ε) :=
            fun i hi ↦ lt_of_not_ge fun hle ↦ (mem_sdiff.mp hfK).2
              (mem_filter.mpr ⟨mem_univ _, i, hi, mem_filter.mpr ⟨mem_univ _, hle⟩⟩)
          have h1 : ∏ i ∈ I', (#(allowedColorsI g r fJ fK i) : ℝ) ≤ ((t : ℝ) ^ (1 - ε)) ^ m' :=
            (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
              fun i hi ↦ (hlt i hi).le).trans_eq (by simp [hI'card])
          refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg htpos.le _)).trans ?_
          rw [← Real.rpow_natCast ((t : ℝ) ^ (1 - ε)) m', ← Real.rpow_natCast (t : ℝ) (n - m'),
            ← Real.rpow_mul htpos.le, ← Real.rpow_add htpos]
          refine Real.rpow_le_rpow_of_exponent_le ht1.le ?_; rw [Nat.cast_sub hm'_le]
          have : (n : ℝ) ≤ 2 * (m' : ℝ) := (by exact_mod_cast hm'_ge); nlinarith
      calc _ ≤ (#(Finset.univ \ BadF) : ℝ) * (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) :=
            (Finset.sum_le_sum htermG).trans_eq (by simp)
        _ ≤ (t : ℝ) ^ n * (t : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (card_le_univ _).trans (by simp [Fintype.card_fin])) (by positivity)
        _ = (t : ℝ) ^ ((2 - ε / 2) * (n : ℝ)) := by
            rw [← Real.rpow_natCast (t : ℝ) n, ← Real.rpow_add htpos]; congr 1; ring
        _ ≤ (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by nlinarith)
    linarith
  have hSlow_le : (#Slow : ℝ) ≤
      (2 : ℝ) ^ n * ((n : ℝ) + 1) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) := by
    have hpc : (#(I₂.powersetCard m') : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : #(I₂.powersetCard m') ≤ 2 ^ #I₂ := (card_le_card fun _ hs ↦
        mem_powerset.mpr (mem_powersetCard.mp hs).1).trans_eq (card_powerset I₂)
      exact_mod_cast h1.trans (Nat.pow_le_pow_right (by omega)
        ((card_le_univ I₂).trans_eq (Fintype.card_fin n)))
    calc (#Slow : ℝ) ≤ ∑ I' ∈ I₂.powersetCard m', (#(Fiber I') : ℝ) :=
          by exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      _ ≤ (#(I₂.powersetCard m') : ℝ) * (((n : ℝ) + 1) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ))) :=
          (Finset.sum_le_sum hfiber_le).trans_eq (by simp)
      _ ≤ (2 : ℝ) ^ n * (((n : ℝ) + 1) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hpc (by positivity)
      _ = (2 : ℝ) ^ n * ((n : ℝ) + 1) * (t : ℝ) ^ ((2 - ε / 4) * (n : ℝ)) := by ring
  have h4n : (2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ (t : ℝ) ^ (3 * ε / 20 * (n : ℝ)) :=
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n) :
      ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n) (by positivity)).trans_eq (by rw [← mul_pow]; norm_num :
      (2 : ℝ) ^ n * (2 : ℝ) ^ n =
        (4 : ℝ) ^ n)).trans ((pow_le_pow_left₀ (by norm_num) ht n).trans_eq
      (by rw [← Real.rpow_natCast ((t : ℝ) ^ (3 * ε / 20)) n, ← Real.rpow_mul htpos.le]))
  refine hSlow_le.trans ((mul_le_mul_of_nonneg_right h4n (by positivity)).trans ?_)
  rw [← Real.rpow_add htpos]; exact Real.rpow_le_rpow_of_exponent_le ht1.le (by nlinarith)

/-! ## Section 5: Lemma 2.5 (`lem:blue`) and Pair-Coloring Corollary -/

private def takePrefix {α : Type*} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (f : Fin r₂ → α) : Fin r₁ → α :=
  fun j ↦ f ⟨j.1, lt_of_lt_of_le j.2 h⟩
private lemma takePrefix_le_rfl {α : Type*} {r : ℕ} (f : Fin r → α) :
    takePrefix le_rfl f = f := by funext ⟨_, _⟩; rfl
private lemma snoc_takePrefix {α : Type*} {r : ℕ} (f : Fin (r + 1) → α) :
    Fin.snoc (takePrefix (Nat.le_succ r) f) (f ⟨r, Nat.lt_succ_self r⟩) = f :=
  funext <| Fin.lastCases (by rw [Fin.snoc_last]; rfl) (fun _ ↦ by rw [Fin.snoc_castSucc]; rfl)
private lemma antitone_le_zero (S : ℕ → ℕ) : ∀ k, (∀ s < k, S (s + 1) ≤ S s) → S k ≤ S 0
  | 0, _ => le_rfl
  | k + 1, hk => (hk k (by omega)).trans (antitone_le_zero S k fun s hs ↦ hk s (by omega))
private lemma sum_telescope_nat (S : ℕ → ℕ) :
    ∀ k, (∀ s < k, S (s + 1) ≤ S s) → ∑ s ∈ Finset.range k, (S s - S (s + 1)) = S 0 - S k
  | 0, _ => by simp
  | k + 1, hk => by
    have := hk k (by omega); have := antitone_le_zero S k fun s hs ↦ hk s (by omega)
    rw [Finset.sum_range_succ, sum_telescope_nat S k fun s hs ↦ hk s (by omega)]; omega
private lemma extProd_eq_card_blue {n t : ℕ} (g : Fin t → Fin t → Fin t → Bool)
    (fJ : Fin n → (Fin n → Fin t) × (Fin n → Fin t)) :
    extProd g n fJ = #(Finset.univ.filter fun fIK : Fin n → Fin n → Fin t ↦
      ∀ i j k : Fin n, g ((fJ j).1 i) ((fJ j).2 k) (fIK i k) = true) := by
  rw [show #(Finset.univ.filter fun fIK : Fin n → Fin n → Fin t ↦
        ∀ i j k : Fin n, g ((fJ j).1 i) ((fJ j).2 k) (fIK i k) = true) =
      #(Fintype.piFinset fun p : Fin n × Fin n ↦ compatSet g n fJ p.1 p.2) from Finset.card_bij
    (fun fIK _ p ↦ fIK p.1 p.2) (fun _ h ↦ Fintype.mem_piFinset.mpr fun p ↦ mem_filter.mpr
      ⟨mem_univ _, fun j ↦ (mem_filter.mp h).2 p.1 j p.2⟩) (fun _ _ _ _ h ↦ funext fun i ↦
      funext fun k ↦ congr_fun h (i, k)) (fun φ h ↦ ⟨fun i k ↦ φ (i, k), mem_filter.mpr
      ⟨mem_univ _, fun i j k ↦ (mem_filter.mp (Fintype.mem_piFinset.mp h (i, k))).2 j⟩, rfl⟩),
    Fintype.card_piFinset, Fintype.prod_prod_type]; rfl
private lemma card_blue_pair_functions_le_of_cond {t n : ℕ} {ε : ℝ}
    {g : Fin t → Fin t → Fin t → Bool} (hε0 : 0 < ε)
    (ht : (4 : ℝ) ≤ (t : ℝ) ^ (3 * ε / 20)) (hn : 32 * t ^ 2 ≤ n)
    (hn_exp : (2 : ℝ) ^ t * ((n + 1 : ℕ) : ℝ) ^ (8 * t ^ 2) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 12))
    (hn_eps : (100 : ℝ) ≤
      ε * (n : ℝ)) (hg : HasNoBlueTripartite ε g) : (#(Finset.univ.filter fun p :
        (Fin n → Fin n → Fin t) × (Fin n → Fin n → Fin t) × (Fin n → Fin n → Fin t) ↦
        ∀ i j k : Fin n, g (p.1 i j) (p.2.1 j k) (p.2.2 i k) = true) : ℝ) ≤
      (t : ℝ) ^ ((3 - ε / 50) * (n : ℝ) ^ 2) := by classical
  have ht2 : 2 ≤ t := two_le_of_four_le_rpow hε0 ht
  have hn1 : 1 ≤ n := (by nlinarith); have htpos : (0 : ℝ) < t := (by positivity)
  have ht1 : (1 : ℝ) < t := by exact_mod_cast ht2
  let δ := ε / 50; let FJ_type := Fin n → (Fin n → Fin t) × (Fin n → Fin t)
  let F_set := Finset.univ.filter fun p : FJ_type × (Fin n → Fin n → Fin t) ↦
    ∀ i j k : Fin n, g ((p.1 j).1 i) ((p.1 j).2 k) (p.2 i k) = true
  have hF_bij : #(Finset.univ.filter fun p :
      (Fin n → Fin n → Fin t) × (Fin n → Fin n → Fin t) × (Fin n → Fin n → Fin t) ↦
      ∀ i j k : Fin n, g (p.1 i j) (p.2.1 j k) (p.2.2 i k) = true) = #F_set :=
    Finset.card_bij (fun p _ ↦ (fun j ↦ (fun i ↦ p.1 i j, fun k ↦ p.2.1 j k), p.2.2))
      (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (funext fun i ↦ funext fun j ↦ congrArg (fun q ↦ (q.1 j).1 i) h)
        (Prod.ext (funext fun j ↦ funext fun k ↦ congrArg (fun q ↦ (q.1 j).2 k) h)
          (congrArg (fun q : FJ_type × (Fin n → Fin n → Fin t) ↦ q.2) h)))
      (fun q h ↦ ⟨(fun i j ↦ (q.1 j).1 i, fun j k ↦ (q.1 j).2 k, q.2),
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩, rfl⟩)
  let FJ := Finset.univ.filter fun fJ : FJ_type ↦
    (t : ℝ) ^ ((1 - 2 * δ) * (n : ℝ) ^ 2) ≤ (extProd g n fJ : ℝ)
  have hFJ_bound : (#FJ : ℝ) ≤ (t : ℝ) ^ ((2 - 2 * δ) * (n : ℝ) ^ 2) := by
    let slowSteps : FJ_type → Finset (Fin n) := fun fJ ↦ Finset.univ.filter fun s : Fin n ↦
      extSum g s.1 (takePrefix s.2.le fJ) -
        extSum g (s.1 + 1) (takePrefix (Nat.succ_le_of_lt s.2) fJ) ≤ 2 * n * t
    have hslow_ge : ∀ fJ : FJ_type, n ≤ 2 * #(slowSteps fJ) := fun fJ ↦ by
      let Sseq : ℕ → ℕ := fun k ↦ if hk : k ≤ n then extSum g k (takePrefix hk fJ) else 0
      have hS_ant : ∀ s < n, Sseq (s + 1) ≤ Sseq s := fun s hs ↦ by
        simp only [Sseq, hs.le, Nat.succ_le_of_lt hs, ↓reduceDIte]
        rw [← snoc_takePrefix (takePrefix (Nat.succ_le_of_lt hs) fJ)]; exact extSum_snoc_le g s _ _
      let drop : Fin n → ℕ := fun s ↦ extSum g s.1 (takePrefix s.2.le fJ) -
        extSum g (s.1 + 1) (takePrefix (Nat.succ_le_of_lt s.2) fJ)
      have hsum_drop : ∑ s : Fin n, drop s ≤ n ^ 2 * t := by
        rw [Finset.sum_congr rfl fun s _ ↦ (by simp only [drop, Sseq, s.2.le,
          Nat.succ_le_of_lt s.2, ↓reduceDIte] : drop s = Sseq s.1 - Sseq (s.1 + 1)),
          Fin.sum_univ_eq_sum_range fun s ↦ Sseq s - Sseq (s + 1), sum_telescope_nat Sseq n hS_ant]
        have := extSum_zero g (takePrefix (Nat.zero_le n) fJ); simp_all [Sseq]
      have hmul : #(Finset.univ \ slowSteps fJ) * (2 * n * t + 1) ≤ n ^ 2 * t :=
        (card_sdiff_mul_le_sum drop (2 * n * t)).trans hsum_drop
      have hcompl := (card_compl_add (slowSteps fJ)).trans (Fintype.card_fin n)
      have : 2 * #(Finset.univ \ slowSteps fJ) < n := by
        by_contra hle; push Not at hle
        have h2 := Nat.mul_le_mul_left 2 hmul; rw [← mul_assoc, sq] at h2
        have h1 := (Nat.mul_le_mul_right (2 * n * t + 1) hle).trans h2
        rw [show n * (2 * n * t + 1) = 2 * (n * n * t) + n by ring] at h1; omega
      omega
    let goodPrefixes (S : Finset (Fin n)) (r : ℕ) (hr : r ≤ n) :
        Finset (Fin r → (Fin n → Fin t) × (Fin n → Fin t)) :=
      Finset.univ.filter fun fJr ↦ (t : ℝ) ^ ((1 - 2 * δ) * (n : ℝ) ^ 2) ≤ (extProd g r fJr : ℝ) ∧
        ∀ s (hs : s < r), ⟨s, lt_of_lt_of_le hs hr⟩ ∈ S → extSum g s (takePrefix hs.le fJr) -
          extSum g (s + 1) (takePrefix (Nat.succ_le_of_lt hs) fJr) ≤ 2 * n * t
    have hpref_bound : ∀ (S : Finset (Fin n)) (r : ℕ) (hr : r ≤ n), (#(goodPrefixes S r hr) : ℝ) ≤
        (t : ℝ) ^ (2 * (n : ℝ) * (r : ℝ) -
          5 * δ * (n : ℝ) * (#(S.filter fun s : Fin n ↦ s.1 < r) : ℝ)) := by
      intro S r; induction r with
      | zero =>
        intro hr; rw [show S.filter (fun s : Fin n ↦ s.1 < 0) = ∅ by ext; simp, card_empty]
        simp only [CharP.cast_eq_zero, mul_zero, sub_self, Real.rpow_zero]
        exact_mod_cast (card_le_univ _).trans (by simp)
      | succ r ih =>
        intro hr1; have hr : r ≤ n := (by omega)
        rw [Finset.card_eq_sum_card_fiberwise (f := takePrefix (Nat.le_succ r))
          (t := goodPrefixes S r hr) fun fJr1 hf ↦ by
            have hm := (mem_filter.mp hf).2
            have hdec := extProd_snoc_le g r (takePrefix (Nat.le_succ r) fJr1)
              (fJr1 ⟨r, Nat.lt_succ_self r⟩); rw [snoc_takePrefix] at hdec
            refine mem_filter.mpr ⟨mem_univ _, hm.1.trans (by exact_mod_cast hdec),
              fun s hs hsS ↦ ?_⟩
            convert hm.2 s (by omega) hsS using 2 <;> (rw [extSum_def]; rfl)]
        have hfib_le : ∀ fJr ∈ goodPrefixes S r hr, (#((goodPrefixes S (r + 1) hr1).filter
            fun fJr1 ↦ takePrefix (Nat.le_succ r) fJr1 = fJr) : ℝ) ≤
            (if (⟨r, hr1⟩ : Fin n) ∈ S then (t : ℝ) ^ ((2 - 5 * δ) * (n : ℝ))
             else (t : ℝ) ^ (2 * (n : ℝ))) := fun fJr hfJr ↦ by
          let Fib := (goodPrefixes S (r + 1) hr1).filter (takePrefix (Nat.le_succ r) · = fJr)
          have hinj : Set.InjOn (fun fJr1 : Fin (r + 1) → (Fin n → Fin t) × (Fin n → Fin t) ↦
              fJr1 ⟨r, Nat.lt_succ_self r⟩) Fib :=
            fun a ha b hb hEq ↦ by rw [← snoc_takePrefix a, ← snoc_takePrefix b,
              (mem_filter.mp (mem_coe.mp ha)).2, (mem_filter.mp (mem_coe.mp hb)).2,
              show a ⟨r, Nat.lt_succ_self r⟩ = b ⟨r, Nat.lt_succ_self r⟩ from hEq]
          rw [← card_image_of_injOn hinj]; split_ifs with hrS
          · have hsubS : Fib.image (fun fJr1 ↦ fJr1 ⟨r, Nat.lt_succ_self r⟩) ⊆ Finset.univ.filter
                fun fjr ↦ extSum g r fJr - extSum g (r + 1) (Fin.snoc fJr fjr) ≤ 2 * n * t := by
              intro fjr hfjr; rcases mem_image.mp hfjr with ⟨fJr1, hf1, rfl⟩
              have hf1' := mem_filter.mp hf1
              have hcond := (mem_filter.mp hf1'.1).2.2 r (Nat.lt_succ_self r) hrS
              rw [hf1'.2, takePrefix_le_rfl] at hcond
              conv_lhs at hcond => rw [← snoc_takePrefix fJr1, hf1'.2]
              exact mem_filter.mpr ⟨mem_univ _, hcond⟩
            exact (by exact_mod_cast card_le_card hsubS : (#(Fib.image _) : ℝ) ≤ _).trans
              (card_slow_step_le hε0 ht hn hn_exp hg (mem_filter.mp hfJr).2.1)
          · exact (Nat.cast_le.mpr ((card_le_univ _).trans_eq (by
              simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring)) :
              (#(Fib.image _) : ℝ) ≤ ((t ^ (2 * n) : ℕ) : ℝ)).trans_eq (by
              rw [Nat.cast_pow, ← Real.rpow_natCast (t : ℝ) (2 * n), Nat.cast_mul, Nat.cast_ofNat])
        have hsum_cast : ((∑ fJr ∈ goodPrefixes S r hr, #((goodPrefixes S (r + 1) hr1).filter
            fun fJr1 ↦ takePrefix (Nat.le_succ r) fJr1 = fJr) : ℕ) : ℝ) ≤
            (#(goodPrefixes S r hr) : ℝ) * (if (⟨r, hr1⟩ : Fin n) ∈ S then
              (t : ℝ) ^ ((2 - 5 * δ) * (n : ℝ)) else (t : ℝ) ^ (2 * (n : ℝ))) := by
          rw [Nat.cast_sum]; exact (Finset.sum_le_sum hfib_le).trans_eq (by simp [nsmul_eq_mul])
        refine hsum_cast.trans <| (mul_le_mul_of_nonneg_right (ih hr) (by positivity)).trans ?_
        split_ifs with hrS <;> rw [← Real.rpow_add htpos] <;>
          refine Real.rpow_le_rpow_of_exponent_le ht1.le (le_of_eq ?_)
        · have heq : S.filter (fun s : Fin n ↦ s.1 < r + 1) =
              insert ⟨r, hr1⟩ (S.filter fun s : Fin n ↦ s.1 < r) := by
            ext x; simp only [mem_filter, mem_insert, Fin.ext_iff]
            exact ⟨fun ⟨hx, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim (fun h' ↦ Or.inr ⟨hx, h'⟩)
              Or.inl, fun h ↦ h.elim (fun h' ↦ ⟨(Fin.ext h' : x = ⟨r, hr1⟩).symm ▸ hrS,
                by omega⟩) (fun ⟨hx, h'⟩ ↦ ⟨hx, by omega⟩)⟩
          rw [heq, card_insert_of_notMem (by simp)]; simp only [Nat.cast_add, Nat.cast_one]; ring
        · have heq : S.filter (fun s : Fin n ↦ s.1 < r + 1) =
              S.filter fun s : Fin n ↦ s.1 < r := by
            ext x; simp only [mem_filter]
            exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, (Nat.lt_succ_iff_lt_or_eq.mp h).resolve_right fun h' ↦
              hrS ((Fin.ext h' : x = ⟨r, hr1⟩) ▸ hx)⟩,
              fun ⟨hx, h⟩ ↦ ⟨hx, Nat.lt_succ_of_lt h⟩⟩
          rw [heq]; simp only [Nat.cast_add, Nat.cast_one]; ring
    let SlowSets := (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ n ≤ 2 * #S
    have hFJ_cov : FJ ⊆ SlowSets.biUnion fun S ↦ goodPrefixes S n le_rfl := fun fJ hfJ ↦
      mem_biUnion.mpr ⟨slowSteps fJ, mem_filter.mpr ⟨mem_univ _, hslow_ge fJ⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hfJ).2, fun _ _ hsS ↦ (mem_filter.mp hsS).2⟩⟩
    have hSlow_term : ∀ S ∈ SlowSets, (#(goodPrefixes S n le_rfl) : ℝ) ≤
        (t : ℝ) ^ ((2 - 5 / 2 * δ) * (n : ℝ) ^ 2) := fun S hS ↦
      (hpref_bound S n le_rfl).trans <| Real.rpow_le_rpow_of_exponent_le ht1.le (by
        have hSnR : (n : ℝ) ≤ 2 * (#S : ℝ) := by exact_mod_cast (mem_filter.mp hS).2
        have hδn : 0 ≤ δ * (n : ℝ) := (by positivity)
        rw [Finset.filter_true_of_mem fun s _ ↦ s.2]; nlinarith)
    have h2n_le : (2 : ℝ) ^ n ≤ (t : ℝ) ^ (δ / 2 * (n : ℝ) ^ 2) :=
      (pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr ht2) n).trans <|
        (Real.rpow_natCast (t : ℝ) n).symm.trans_le (Real.rpow_le_rpow_of_exponent_le ht1.le
          (by have hδn : 1 ≤ δ / 2 * (n : ℝ) := (by dsimp [δ]; linarith); nlinarith))
    calc (#FJ : ℝ) ≤ ∑ S ∈ SlowSets, (#(goodPrefixes S n le_rfl) : ℝ) :=
          by exact_mod_cast (card_le_card hFJ_cov).trans card_biUnion_le
      _ ≤ (#SlowSets : ℝ) * (t : ℝ) ^ ((2 - 5 / 2 * δ) * (n : ℝ) ^ 2) :=
          (Finset.sum_le_sum hSlow_term).trans_eq (by simp)
      _ ≤ (2 : ℝ) ^ n * (t : ℝ) ^ ((2 - 5 / 2 * δ) * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_univ SlowSets).trans (by simp)) (by positivity)
      _ ≤ (t : ℝ) ^ (δ / 2 * (n : ℝ) ^ 2) * (t : ℝ) ^ ((2 - 5 / 2 * δ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h2n_le (by positivity)
      _ = (t : ℝ) ^ ((2 - 2 * δ) * (n : ℝ) ^ 2) := by rw [← Real.rpow_add htpos]; congr 1; ring
  have hF_split : (#F_set : ℝ) =
      (∑ fJ ∈ FJ, (extProd g n fJ : ℝ)) + ∑ fJ ∈ Finset.univ \ FJ, (extProd g n fJ : ℝ) := by
    have hnat : #F_set = ∑ fJ : FJ_type, extProd g n fJ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) fun _ _ ↦ mem_univ _]
      refine Finset.sum_congr rfl fun fJ _ ↦ ?_; rw [extProd_eq_card_blue]
      exact Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, fun i j k ↦ by
        have := (mem_filter.mp (mem_filter.mp hp).1).2 i j k; rwa [(mem_filter.mp hp).2] at this⟩)
        (fun a ha b hb hEq ↦ Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hEq)
        (fun fIK h ↦ ⟨(fJ, fIK), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp h).2⟩, rfl⟩, rfl⟩)
    rw [hnat, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      (subset_univ _)]; push_cast; rfl
  have hFJ_sum_le : (∑ fJ ∈ FJ, (extProd g n fJ : ℝ)) ≤ (t : ℝ) ^ ((3 - 2 * δ) * (n : ℝ) ^ 2) := by
    have htriv : ∀ fJ : FJ_type, (extProd g n fJ : ℝ) ≤ (t : ℝ) ^ (n ^ 2) := fun fJ ↦ by
      rw [extProd_eq_card_blue]; exact_mod_cast (card_le_univ _).trans_eq
        (by simp only [Fintype.card_fun, Fintype.card_fin]; rw [← pow_mul, ← sq])
    calc _ ≤ (#FJ : ℝ) * (t : ℝ) ^ (n ^ 2) :=
          (Finset.sum_le_sum fun fJ _ ↦ htriv fJ).trans_eq (by simp)
      _ ≤ (t : ℝ) ^ ((2 - 2 * δ) * (n : ℝ) ^ 2) * (t : ℝ) ^ (n ^ 2) :=
          mul_le_mul_of_nonneg_right hFJ_bound (by positivity)
      _ = (t : ℝ) ^ ((3 - 2 * δ) * (n : ℝ) ^ 2) := by
          rw [← Real.rpow_natCast (t : ℝ) (n ^ 2), ← Real.rpow_add htpos]; congr 1; push_cast; ring
  have hFJc_sum_le : (∑ fJ ∈ Finset.univ \ FJ, (extProd g n fJ : ℝ)) ≤
      (t : ℝ) ^ ((3 - 2 * δ) * (n : ℝ) ^ 2) := by
    have htriv : ∀ fJ ∈ Finset.univ \ FJ, (extProd g n fJ : ℝ) ≤
        (t : ℝ) ^ ((1 - 2 * δ) * (n : ℝ) ^ 2) := fun fJ hfJ ↦
      (lt_of_not_ge fun h ↦ (mem_sdiff.mp hfJ).2 (mem_filter.mpr ⟨mem_univ _, h⟩)).le
    have hcard_c : (#(Finset.univ \ FJ) : ℝ) ≤ (t : ℝ) ^ (2 * n ^ 2) := by
      exact_mod_cast (card_le_univ _).trans_eq (by simp only [FJ_type, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, ← pow_add, ← pow_mul]; congr 1; ring)
    calc _ ≤ (#(Finset.univ \ FJ) : ℝ) * (t : ℝ) ^ ((1 - 2 * δ) * (n : ℝ) ^ 2) :=
          (Finset.sum_le_sum htriv).trans_eq (by simp)
      _ ≤ (t : ℝ) ^ (2 * n ^ 2) * (t : ℝ) ^ ((1 - 2 * δ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_c (by positivity)
      _ = (t : ℝ) ^ ((3 - 2 * δ) * (n : ℝ) ^ 2) := by
          rw [← Real.rpow_natCast (t : ℝ) (2 * n ^ 2),
            ← Real.rpow_add htpos]; congr 1; push_cast; ring
  have h2_le : (2 : ℝ) ≤ (t : ℝ) ^ (δ * (n : ℝ) ^ 2) :=
    (by exact_mod_cast ht2 : (2 : ℝ) ≤ t).trans ((Real.rpow_one (t : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le ht1.le (by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; dsimp [δ]; nlinarith)))
  rw [hF_bij, hF_split]; calc
    _ ≤ 2 * (t : ℝ) ^ ((3 - 2 * δ) * (n : ℝ) ^ 2) := by
        linarith [add_le_add hFJ_sum_le hFJc_sum_le]
    _ ≤ (t : ℝ) ^ (δ * (n : ℝ) ^ 2) * (t : ℝ) ^ ((3 - 2 * δ) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h2_le (by positivity)
    _ = (t : ℝ) ^ ((3 - ε / 50) * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_add htpos]; congr 1; dsimp [δ]; ring

/-- **Lemma 2.5 (`\label{lem:blue}`, `main.tex:263-265`)**: for any `0 < ε < 1 / 4`, there exist
`t₀` and `n₀ : ℕ → ℕ` such that for any `t ≥ t₀`, `g` with `HasNoBlueTripartite ε g`, and
`n ≥ n₀ t`, at most `t ^ ((3 - ε / 50) * n ^ 2)` triples `(fIJ, fJK, fIK)` are everywhere blue. -/
theorem card_blue_pair_functions_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (t₀ : ℕ) (n₀ : ℕ → ℕ), 2 ≤ t₀ ∧ ∀ (t : ℕ), t₀ ≤ t →
      ∀ (g : Fin t → Fin t → Fin t → Bool), HasNoBlueTripartite ε g →
      ∀ (n : ℕ), n₀ t ≤ n →
        (#(Finset.univ.filter fun p :
            (Fin n → Fin n → Fin t) × (Fin n → Fin n → Fin t) × (Fin n → Fin n → Fin t) ↦
            ∀ i j k : Fin n, g (p.1 i j) (p.2.1 j k) (p.2.2 i k) = true) : ℝ) ≤
          (t : ℝ) ^ ((3 - ε / 50) * (n : ℝ) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := ε * Real.log 2 / 12; have hc : 0 < c := (by positivity)
  let n₀ : ℕ → ℕ := fun t ↦ max (max (32 * t ^ 2) (Nat.ceil (100 / ε)))
    (Nat.ceil ((((t : ℝ) + 32 * (t : ℝ) ^ 2) / c) ^ 2) + 1)
  refine ⟨Nat.ceil ((4 : ℝ) ^ (20 / (3 * ε))), n₀, two_le_ceil_four_rpow hε0 hε1,
    fun t ht g hg n hn ↦ ?_⟩
  have ht2 : 2 ≤ t := (two_le_ceil_four_rpow hε0 hε1).trans ht
  have h4t : (4 : ℝ) ≤ (t : ℝ) ^ (3 * ε / 20) := four_le_rpow_of_ceil_le hε0 ht
  have hn32 : 32 * t ^ 2 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hneps : (100 : ℝ) ≤ ε * (n : ℝ) := ((div_le_iff₀ hε0).mp (Nat.ceil_le.mp
    ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))).trans_eq (mul_comm _ _)
  have hn1 : 1 ≤ n := (by nlinarith); have hn_pos : (0 : ℝ) < n := (by positivity)
  have hn_exp : (2 : ℝ) ^ t * ((n + 1 : ℕ) : ℝ) ^ (8 * t ^ 2) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 12) := by
    have hlog_n1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := log_le_rpow_div (p := 1 / 2) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
        (by norm_num)
      have hrp : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ ((2 : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 4 * n))
          (by norm_num)
      rw [Real.mul_rpow (by norm_num) hn_pos.le, rpow_sq_half (x := (2 : ℝ)) (by norm_num)] at hrp
      linarith
    have hrt : ((t : ℝ) + 32 * (t : ℝ) ^ 2) / c ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (rpow_sq_half (x := ((t : ℝ) + 32 * (t : ℝ) ^ 2) / c) (by positivity)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp (le_trans (by omega)
          ((le_max_right _ _).trans hn))) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hcmul : ((t : ℝ) + 32 * (t : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ c * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (((div_le_iff₀ hc).mp hrt).trans_eq (mul_comm _ c))
        (by positivity)).trans_eq
        (by rw [mul_assoc, rpow_add_one_eq hn_pos (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)])
    have h1 : Real.log 2 * (t : ℝ) ≤ (t : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have := Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [show (0 : ℝ) ≤ t by positivity]
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) * (8 * (t : ℝ) ^ 2) ≤
        (32 * (t : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hlog_n1 (by positivity : 0 ≤ 8 * (t : ℝ) ^ 2)]
    exact exp_comb_le_rpow ht2 (by dsimp [c] at hcmul ⊢; linarith)
  exact card_blue_pair_functions_le_of_cond hε0 h4t hn32 hn_exp hneps hg

private lemma exists_sets_of_isEmbed_Knnn {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {n : ℕ} (hE : (Knnn n).Embeds H) :
    ∃ A B C : Finset V, #A = n ∧ #B = n ∧ #C = n ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ({a, b, c} : Finset V) ∈ H.edges := by
  rcases embeds_iff.mp hE with ⟨f, hf⟩; rw [isEmbed_iff, isHom_iff] at hf; rcases hf with ⟨hi, he⟩
  let part : Fin 3 → Finset V := fun i ↦ Finset.univ.image fun x : Fin (![n, n, n] i) ↦ f ⟨i, x⟩
  have hcard : ∀ i : Fin 3, #(part i) = n := fun i ↦ by
    rw [card_image_of_injective _ fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (hi h)).2, card_fin]
    fin_cases i <;> rfl
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (part i) (part j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, hy⟩
      exact hij (congrArg Sigma.fst (hi hy)).symm
  refine ⟨part 0, part 1, part 2, hcard 0, hcard 1, hcard 2, hdisj 0 1 (by decide),
    hdisj 0 2 (by decide), hdisj 1 2 (by decide), fun a ha b hb c hc ↦ ?_⟩
  rcases mem_image.mp ha with ⟨xa, _, rfl⟩; rcases mem_image.mp hb with ⟨xb, _, rfl⟩
  rcases mem_image.mp hc with ⟨xc, _, rfl⟩
  let g : (i : Fin 3) → Fin (![n, n, n] i) := fun | 0 => xa | 1 => xb | 2 => xc
  have hm := he _ ((mem_completeMultipartite_edges_iff _).mpr ⟨g, rfl⟩)
  rw [Finset.image_image] at hm; convert hm using 1; ext u
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Function.comp_apply]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ h.elim (fun h ↦ ⟨1, h.symm⟩)
    (fun h ↦ ⟨2, h.symm⟩)), fun ⟨i, h⟩ ↦ by fin_cases i <;> simp [g, ← h]⟩
private lemma orderEmbOfFin_triple {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) (he : #({a, b, c} : Finset α) = 3) :
    ({a, b, c} : Finset α).orderEmbOfFin he 0 = a ∧
    ({a, b, c} : Finset α).orderEmbOfFin he 1 = b ∧
    ({a, b, c} : Finset α).orderEmbOfFin he 2 = c := by
  set q := ({a, b, c} : Finset α).orderEmbOfFin he
  have h01 := q.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 := q.strictMono (by decide : (1 : Fin 3) < 2)
  have hm0 := orderEmbOfFin_mem _ he 0; have hm1 := orderEmbOfFin_mem _ he 1
  have hm2 := orderEmbOfFin_mem _ he 2; simp only [mem_insert, mem_singleton] at hm0 hm1 hm2
  rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
  all_goals rw [h0, h1] at h01; rw [h1, h2] at h12; first | exact ⟨h0, h1, h2⟩ | order
private lemma card_badF_le {N m t : ℕ} {ε : ℝ} {g : Fin t → Fin t → Fin t → Bool}
    (htpos : (0 : ℝ) < t) (hm1 : 1 ≤ m) (hblue_m : (#(Finset.univ.filter fun p :
        (Fin m → Fin m → Fin t) × (Fin m → Fin m → Fin t) × (Fin m → Fin m → Fin t) ↦
        ∀ i j k : Fin m, g (p.1 i j) (p.2.1 j k) (p.2.2 i k) = true) : ℝ) ≤
      (t : ℝ) ^ ((3 - ε / 50) * (m : ℝ) ^ 2))
    {I J K : Finset (Fin N)} (hIc : #I = m) (hJc : #J = m) (hKc : #K = m)
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) (hJK : ∀ j ∈ J, ∀ k ∈ K, j < k) :
    (#(Finset.univ.filter fun f : Finset (Fin N) → Fin t ↦
        ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, g (f {i, j}) (f {j, k}) (f {i, k}) = true) : ℝ) ≤
      (t : ℝ) ^ ((3 - ε / 50) * (m : ℝ) ^ 2) *
        (t : ℝ) ^ (Fintype.card (Finset (Fin N)) - 3 * m ^ 2) := by classical
  have hpair_lt : ∀ {a b c d : Fin N}, a < b → c < d →
      ({a, b} : Finset (Fin N)) = {c, d} → a = c ∧ b = d := fun {a b c d} hab hcd heq ↦ by
    have ha : a = c ∨ a = d := by simpa [heq] using (by simp : a ∈ ({a, b} : Finset _))
    have hb : b = c ∨ b = d := by simpa [heq] using (by simp : b ∈ ({a, b} : Finset _))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | order
  let eI := I.orderEmbOfFin hIc; let eJ := J.orderEmbOfFin hJc; let eK := K.orderEmbOfFin hKc
  let mkP : Finset (Fin N) → Finset (Fin N) → Finset (Finset (Fin N)) := fun A B ↦
    (A ×ˢ B).image fun p ↦ ({p.1, p.2} : Finset (Fin N))
  let P := mkP I J ∪ mkP J K ∪ mkP I K
  have hIK_ord : ∀ i ∈ I, ∀ k ∈ K, i < k := fun i hi k hk ↦ by
    obtain ⟨j, hj⟩ := card_pos.mp (hJc ▸ hm1 : 0 < #J); exact (hIJ i hi j hj).trans (hJK j hj k hk)
  have hcard_pair : ∀ {A B : Finset (Fin N)}, #A = m → #B = m → (∀ a ∈ A, ∀ b ∈ B, a < b) →
      #(mkP A B) = m ^ 2 := fun hA hB hlt ↦ by
    rw [card_image_of_injOn fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ by
      have hp := hpair_lt (hlt _ (mem_product.mp (mem_coe.mp h₁)).1 _ (mem_product.mp
        (mem_coe.mp h₁)).2) (hlt _ (mem_product.mp (mem_coe.mp h₂)).1 _ (mem_product.mp
        (mem_coe.mp h₂)).2) heq; exact Prod.ext hp.1 hp.2, card_product, hA, hB, sq]
  have hdisj_img : ∀ {A B C D : Finset (Fin N)}, (∀ a ∈ A, ∀ b ∈ B, a < b) →
      (∀ c ∈ C, ∀ d ∈ D, c < d) → (∀ a ∈ A, ∀ c ∈ C, a ≠ c) ∨ (∀ b ∈ B, ∀ d ∈ D, b ≠ d) →
      Disjoint (mkP A B) (mkP C D) := fun h1 h2 hne ↦ Finset.disjoint_left.mpr fun _ s1 s2 ↦ by
    rcases mem_image.mp s1 with ⟨⟨a, b⟩, hab, rfl⟩; rcases mem_image.mp s2 with ⟨⟨c, d⟩, hcd, heq⟩
    rcases mem_product.mp hab with ⟨ha, hb⟩; rcases mem_product.mp hcd with ⟨hc, hd⟩
    obtain ⟨rfl, rfl⟩ := hpair_lt (h1 a ha b hb) (h2 c hc d hd) heq.symm
    exact hne.elim (fun h ↦ h a ha a hc rfl) (fun h ↦ h b hb b hd rfl)
  have hPcard : #P = 3 * m ^ 2 := by
    have hd12 := hdisj_img hIJ hJK (Or.inl fun a ha c hc h ↦ (hIJ a ha a (h ▸ hc)).false)
    have hd13 := hdisj_img hIJ hIK_ord (Or.inr fun b hb d hd h ↦ (hJK b hb b (h ▸ hd)).false)
    have hd23 := hdisj_img hJK hIK_ord (Or.inl fun a ha c hc h ↦ (hIJ a (h ▸ hc) a ha).false)
    rw [show P = mkP I J ∪ mkP J K ∪ mkP I K by rfl, card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12,
      hcard_pair hIc hJc hIJ, hcard_pair hJc hKc hJK, hcard_pair hIc hKc hIK_ord]; ring
  let Blue := Finset.univ.filter fun p :
      (Fin m → Fin m → Fin t) × (Fin m → Fin m → Fin t) × (Fin m → Fin m → Fin t) ↦
      ∀ i j k : Fin m, g (p.1 i j) (p.2.1 j k) (p.2.2 i k) = true
  let Rest := (Finset.univ : Finset ({S : Finset (Fin N) // S ∉ P} → Fin t))
  let φ : (Finset (Fin N) → Fin t) →
      ((Fin m → Fin m → Fin t) × (Fin m → Fin m → Fin t) × (Fin m → Fin m → Fin t)) ×
        ({S : Finset (Fin N) // S ∉ P} → Fin t) := fun f ↦
    ((fun i j ↦ f {eI i, eJ j}, fun j k ↦ f {eJ j, eK k}, fun i k ↦ f {eI i, eK k}), fun S ↦ f S.1)
  have hcard_bad : #(Finset.univ.filter fun f : Finset (Fin N) → Fin t ↦
      ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, g (f {i, j}) (f {j, k}) (f {i, k}) = true) ≤ #(Blue ×ˢ Rest) := by
    refine card_le_card_of_injOn φ (fun f hf ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        fun i j k ↦ (mem_filter.mp (mem_coe.mp hf)).2 _ (orderEmbOfFin_mem I hIc i)
          _ (orderEmbOfFin_mem J hJc j) _ (orderEmbOfFin_mem K hKc k)⟩, mem_univ _⟩)
      (fun f₁ _ f₂ _ hEq ↦ funext fun S ↦ ?_)
    by_cases hS : S ∈ P
    · have hmem : ∀ {A B : Finset (Fin N)} (hA : #A = m) (hB : #B = m),
          (∀ i j, f₁ {A.orderEmbOfFin hA i, B.orderEmbOfFin hB j} =
            f₂ {A.orderEmbOfFin hA i, B.orderEmbOfFin hB j}) → S ∈ mkP A B → f₁ S = f₂ S :=
        fun {A B} hA hB hp hmS ↦ by
          rcases mem_image.mp hmS with ⟨⟨a, b⟩, hab, rfl⟩
          obtain ⟨i, hi⟩ := (range_orderEmbOfFin A hA).symm.subset
            (mem_coe.mpr (mem_product.mp hab).1)
          obtain ⟨j, hj⟩ := (range_orderEmbOfFin B hB).symm.subset
            (mem_coe.mpr (mem_product.mp hab).2); rw [← hi, ← hj]; exact hp i j
      rcases mem_union.mp hS with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact hmem hIc hJc (fun i j ↦ congr_fun (congr_fun (congrArg (·.1.1) hEq) i) j) h1
        · exact hmem hJc hKc (fun j k ↦ congr_fun (congr_fun (congrArg (·.1.2.1) hEq) j) k) h2
      · exact hmem hIc hKc (fun i k ↦ congr_fun (congr_fun (congrArg (·.1.2.2) hEq) i) k) h3
    · exact congr_fun (congrArg Prod.snd hEq) ⟨S, hS⟩
  have hRest : (#Rest : ℝ) = (t : ℝ) ^ (Fintype.card (Finset (Fin N)) - 3 * m ^ 2) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe P, hPcard,
      Fintype.card_fin]; push_cast; rfl
  exact (Nat.cast_le.mpr hcard_bad : _).trans <|
    (by rw [card_product, Nat.cast_mul, hRest] : (#(Blue ×ˢ Rest) : ℝ) = _).trans_le
      (mul_le_mul_of_nonneg_right hblue_m (by positivity))

/-- Uniform-sampling corollary of Lemma 2.5: for `0 < ε < 1 / 4`, there exist `t₀, n₀` such that
for all `n ≥ n₀`, `t₀ ≤ t ≤ n ^ ε`, `g` with `HasNoBlueTripartite ε g`, and
`N ≤ t ^ (ε * n / 1000)`, there exists `f : Finset (Fin N) → Fin t` with no blue `Knnn n`
under `pairColoring N t f g`. -/
theorem exists_pairColoring_no_blue_Knnn_of_table {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (t₀ n₀ : ℕ), 2 ≤ t₀ ∧ ∀ (n t : ℕ), n₀ ≤ n → t₀ ≤ t → (t : ℝ) ≤ (n : ℝ) ^ ε →
      ∀ (g : Fin t → Fin t → Fin t → Bool), HasNoBlueTripartite ε g →
      ∀ (N : ℕ), (N : ℝ) ≤ (t : ℝ) ^ (ε * (n : ℝ) / 1000) →
        ∃ f : Finset (Fin N) → Fin t,
          ¬ (Knnn n).Embeds ((Kn3 N).colorClass (pairColoring N t f g) true) := by classical
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := ε * Real.log 2 / 48; have hc : 0 < c := (by positivity)
  let n₀ := max (max 12 (Nat.ceil (400 / ε))) (max (96 ^ 2) (Nat.ceil ((65 / c) ^ 4)))
  refine ⟨Nat.ceil ((4 : ℝ) ^ (20 / (3 * ε))), n₀, two_le_ceil_four_rpow hε0 hε1,
    fun n t hn ht htn g hg N hN ↦ ?_⟩
  have ht2 : 2 ≤ t := (two_le_ceil_four_rpow hε0 hε1).trans ht
  have htpos : (0 : ℝ) < t := (by positivity); have ht1 : (1 : ℝ) < t := by exact_mod_cast ht2
  by_cases hN_small : N < 3 * n
  · refine ⟨fun _ ↦ ⟨0, by omega⟩, fun hE ↦ ?_⟩
    obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, _⟩ := exists_sets_of_isEmbed_Knnn hE
    have := (card_le_univ (A ∪ B ∪ C)).trans_eq (Fintype.card_fin N)
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      card_union_of_disjoint hAB, hA, hB, hC] at this; omega
  have hn12 : 12 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := (by positivity); let m := n / 3
  have hm_ge : n ≤ 4 * m := (by omega); have hm_le : 3 * m ≤ n := (by omega)
  have hm1 : 1 ≤ m := (by omega); have hn1_R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have h4t : (4 : ℝ) ≤ (t : ℝ) ^ (3 * ε / 20) := four_le_rpow_of_ceil_le hε0 ht
  have ht_q : (t : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    htn.trans (Real.rpow_le_rpow_of_exponent_le hn1_R hε1.le)
  have ht2_h : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    (pow_le_pow_left₀ htpos.le ht_q 2).trans_eq (by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num)
  have hm32 : 32 * t ^ 2 ≤ m := by
    have h96 : (96 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (rpow_sq_half (x := (96 : ℝ)) (by norm_num)).symm.trans_le (Real.rpow_le_rpow
        (by positivity) (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have h96N : 96 * t ^ 2 ≤ n := by
      exact_mod_cast (mul_le_mul_of_nonneg_left ht2_h (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right h96 (by positivity)).trans_eq
          (rpow_add_one_eq hn_pos (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)))
    omega
  have hmeps : (100 : ℝ) ≤ ε * (m : ℝ) := by
    have := ((div_le_iff₀ hε0).mp (Nat.ceil_le.mp ((le_max_right _ _).trans
      ((le_max_left _ _).trans hn)))).trans_eq (mul_comm _ _)
    have : (n : ℝ) ≤ 4 * (m : ℝ) := (by exact_mod_cast hm_ge); nlinarith
  have hm_exp : (2 : ℝ) ^ t * ((m + 1 : ℕ) : ℝ) ^ (8 * t ^ 2) ≤ (t : ℝ) ^ (ε * (m : ℝ) / 12) := by
    have hlog_m : Real.log ((m + 1 : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have := log_le_rpow_div (p := 1 / 4) (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
        (by norm_num)
      have := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n) :
        ((m + 1 : ℕ) : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith [Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4)]
    have h65_n : 65 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ c * (n : ℝ) := by
      have h65 := (rpow_four_quarter (x := 65 / c) (by positivity)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp ((le_max_right _ _).trans
          ((le_max_right _ _).trans hn))) (by norm_num : (0 : ℝ) ≤ 1 / 4))
      exact (mul_le_mul_of_nonneg_right (((div_le_iff₀ hc).mp h65).trans_eq (mul_comm _ c))
        (by positivity)).trans_eq
        (by rw [mul_assoc, rpow_add_one_eq hn_pos (by norm_num : (1 : ℝ) / 4 + 3 / 4 = 1)])
    have h1 : Real.log 2 * (t : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      exact ((mul_le_mul (by linarith) ht_q htpos.le (by norm_num)).trans_eq (one_mul _)).trans
        ((le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1_R
          (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq (by rw [← Real.rpow_add hn_pos]; norm_num))
    have h2 : Real.log ((m + 1 : ℕ) : ℝ) * (8 * (t : ℝ) ^ 2) ≤ 64 * (n : ℝ) ^ ((3 : ℝ) / 4) :=
      (mul_le_mul hlog_m (mul_le_mul_of_nonneg_left ht2_h (by norm_num : (0 : ℝ) ≤ 8))
        (by positivity) (by positivity)).trans_eq (by rw [show (8 * (n : ℝ) ^ ((1 : ℝ) / 4)) *
          (8 * (n : ℝ) ^ ((1 : ℝ) / 2)) = 64 * ((n : ℝ) ^ ((1 : ℝ) / 4) *
            (n : ℝ) ^ ((1 : ℝ) / 2)) by ring, ← Real.rpow_add hn_pos]; norm_num)
    have hcm : c * (n : ℝ) ≤ Real.log 2 * (ε * (m : ℝ) / 12) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_ge : (n : ℝ) ≤ 4 * m) hc.le).trans_eq
        (by dsimp [c]; ring)
    exact exp_comb_le_rpow ht2 (by linarith)
  have hblue_m := card_blue_pair_functions_le_of_cond hε0 h4t hm32 hm_exp hmeps hg
  let Q := (Finset.univ : Finset (Fin N)).powersetCard m
  let Trips := (Q ×ˢ Q ×ˢ Q).filter fun q ↦
    (∀ i ∈ q.1, ∀ j ∈ q.2.1, i < j) ∧ (∀ j ∈ q.2.1, ∀ k ∈ q.2.2, j < k)
  let BadF : (Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) →
      Finset (Finset (Fin N) → Fin t) := fun q ↦ Finset.univ.filter fun f ↦
    ∀ i ∈ q.1, ∀ j ∈ q.2.1, ∀ k ∈ q.2.2, g (f {i, j}) (f {j, k}) (f {i, k}) = true
  let D := Fintype.card (Finset (Fin N))
  let BadTotal := Finset.univ.filter fun f : Finset (Fin N) → Fin t ↦
    (Knnn n).Embeds ((Kn3 N).colorClass (pairColoring N t f g) true)
  have hcov_all : BadTotal ⊆ Trips.biUnion BadF := fun f hf ↦ by
    obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, hed⟩ :=
      exists_sets_of_isEmbed_Knnn (mem_filter.mp hf).2
    obtain ⟨I, J, K, hI, hJ, hK, hperm, hIJ, hJK⟩ :=
      exists_ordered_tripartite_sub hAB hAC hBC (hA ▸ hm_le) (hB ▸ hm_le) (hC ▸ hm_le)
    refine mem_biUnion.mpr ⟨(I, J, K), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, hI⟩, mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hJ⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hK⟩⟩⟩, hIJ, hJK⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi j hj k hk ↦ ?_⟩⟩
    have hij := hIJ i hi j hj; have hjk := hJK j hj k hk; have hik := hij.trans hjk
    have hcard3 : #({i, j, k} : Finset (Fin N)) = 3 := by
      simp [card_insert_of_notMem, hij.ne, hjk.ne, hik.ne]
    have hmem_col : ({i, j, k} : Finset (Fin N)) ∈
        ((Kn3 N).colorClass (pairColoring N t f g) true).edges := by
      rcases hperm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hed i (h1 hi) j (h2 hj) k (h3 hk)
      · rw [Finset.pair_comm j k]; exact hed i (h1 hi) k (h3 hk) j (h2 hj)
      · rw [Finset.insert_comm i j {k}]; exact hed j (h2 hj) i (h1 hi) k (h3 hk)
      · rw [pair_comm j k, insert_comm i k {j}]; exact hed k (h3 hk) i (h1 hi) j (h2 hj)
      · rw [insert_comm i j {k}, pair_comm i k]; exact hed j (h2 hj) k (h3 hk) i (h1 hi)
      · rw [pair_comm j k, insert_comm i k {j}, pair_comm i j]
        exact hed k (h3 hk) j (h2 hj) i (h1 hi)
    have hpc := (mem_edges_colorClass_iff.mp hmem_col).2
    simp only [pairColoring_def, hcard3, ↓reduceDIte] at hpc
    obtain ⟨hq0, hq1, hq2⟩ := orderEmbOfFin_triple hij hjk hcard3
    rwa [hq0, hq1, hq2, Finset.pair_comm k i] at hpc
  let T := (t : ℝ) ^ ((3 - ε / 50) * (m : ℝ) ^ 2)
  have hBadF_le : ∀ q ∈ Trips, (#(BadF q) : ℝ) ≤ T * (t : ℝ) ^ (D - 3 * m ^ 2) :=
    fun ⟨I, J, K⟩ hq ↦ by
      rcases mem_filter.mp hq with ⟨hqP, hIJ, hJK⟩; rcases mem_product.mp hqP with ⟨hI, hJKp⟩
      exact card_badF_le htpos hm1 hblue_m (mem_powersetCard.mp hI).2
        (mem_powersetCard.mp (mem_product.mp hJKp).1).2
        (mem_powersetCard.mp (mem_product.mp hJKp).2).2 hIJ hJK
  have hTrips_le : (#Trips : ℝ) ≤ (N : ℝ) ^ n := by
    have h1 : #Trips ≤ (N.choose m) ^ 3 := (card_le_card (filter_subset _ _)).trans_eq
      (by simp only [Q, card_product, card_powersetCard, card_univ, Fintype.card_fin]; ring)
    exact_mod_cast (h1.trans ((Nat.pow_le_pow_left (Nat.choose_le_pow N m) 3).trans_eq
      (by rw [← pow_mul]; ring_nf))).trans (Nat.pow_le_pow_right (by omega) hm_le)
  have hN_pow_n : (N : ℝ) ^ n ≤ (t : ℝ) ^ (ε * (n : ℝ) ^ 2 / 1000) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN n
    rwa [← Real.rpow_natCast ((t : ℝ) ^ (ε * (n : ℝ) / 1000)) n, ← Real.rpow_mul htpos.le,
      show ε * (n : ℝ) / 1000 * (n : ℝ) = ε * (n : ℝ) ^ 2 / 1000 by ring] at h1
  have hD3 : 3 * m ^ 2 ≤ D := by
    have hN4 : 4 ≤ N := (by omega)
    have hN2 : N ^ 2 ≤ 2 ^ N := by
      clear * -hN4; induction N, hN4 using Nat.le_induction with
      | base => decide
      | succ k _ ih => have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := (by nlinarith); rw [pow_succ' 2 k]; omega
    have : 3 * m ^ 2 ≤ N ^ 2 := (by nlinarith); have hD_eq : D = 2 ^ N := by simp [D]
    omega
  have hlt_exp : (N : ℝ) ^ n * T < (t : ℝ) ^ (3 * (m : ℝ) ^ 2) := by
    refine (mul_le_mul_of_nonneg_right hN_pow_n (by positivity)).trans_lt ?_
    rw [← Real.rpow_add htpos]; refine (Real.rpow_lt_rpow_left_iff ht1).mpr ?_
    have : (n : ℝ) ≤ 4 * (m : ℝ) := (by exact_mod_cast hm_ge)
    have : ε * (n : ℝ) ^ 2 ≤ ε * (16 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε0.le
    linarith [mul_pos hε0 (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  have hBadTotal_lt : (#BadTotal : ℝ) < (t : ℝ) ^ D :=
    calc (#BadTotal : ℝ) ≤ ∑ q ∈ Trips, (#(BadF q) : ℝ) :=
          by exact_mod_cast (card_le_card hcov_all).trans card_biUnion_le
      _ ≤ (#Trips : ℝ) * T * (t : ℝ) ^ (D - 3 * m ^ 2) :=
          (Finset.sum_le_sum hBadF_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
      _ ≤ (N : ℝ) ^ n * T * (t : ℝ) ^ (D - 3 * m ^ 2) := by gcongr
      _ < (t : ℝ) ^ (3 * (m : ℝ) ^ 2) * (t : ℝ) ^ (D - 3 * m ^ 2) :=
          mul_lt_mul_of_pos_right hlt_exp (pow_pos htpos _)
      _ = (t : ℝ) ^ D := by
          rw [show (3 : ℝ) * (m : ℝ) ^ 2 = ((3 * m ^ 2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, ← pow_add, Nat.add_sub_of_le hD3]
  have hBadTotal_ltN : #BadTotal < Fintype.card (Finset (Fin N) → Fin t) :=
    (by exact_mod_cast hBadTotal_lt : #BadTotal < t ^ D).trans_eq (by simp [D, Fintype.card_fin])
  by_contra hno; push Not at hno
  exact hBadTotal_ltN.not_ge (card_le_card fun f hf ↦ mem_filter.mpr ⟨mem_univ _, hno f⟩)

end

end Papers.arxiv_2404_02021
