module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.Defs

/-!
# Harmonic Stuffle Product and Reversal Relations for Finite Euler Sums

This module formalizes the signed harmonic stuffle product `signedStuffle`, the product identity
$\zeta_{\mathcal{A}}(\mathbf{u})\zeta_{\mathcal{A}}(\mathbf{v}) = \sum_{\mathbf{w} \in
\mathbf{u} * \mathbf{v}} \zeta_{\mathcal{A}}(\mathbf{w})$, weight-graded multiplication
$\mathsf{FES}_{w_1} \cdot \mathsf{FES}_{w_2} \subseteq \mathsf{FES}_{w_1 + w_2}$, and the
reversal identity $\zeta_{\mathcal{A}}(\overline{\mathbf{s}}) = (-1)^{|\mathbf{s}| +
\mathrm{neg}(\mathbf{s})} \zeta_{\mathcal{A}}(\mathbf{s})$ from Jianqiang Zhao, *Finite and
Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values*
(`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section FundamentalRelations
/-! #### Harmonic Stuffle Product for Finite Euler Sums -/

/-- Stuffle multiplication of two signed positive integers: signs multiply and exponents add. -/
def signedIndexMul : SignedIndex → SignedIndex → SignedIndex
  | .pos a, .pos b => .pos (a + b)
  | .pos a, .neg b => .neg (a + b)
  | .neg a, .pos b => .neg (a + b)
  | .neg a, .neg b => .pos (a + b)

lemma signedIndexMul_def (a b : SignedIndex) :
    signedIndexMul a b = match a, b with
      | .pos a, .pos b => .pos (a + b)
      | .pos a, .neg b => .neg (a + b)
      | .neg a, .pos b => .neg (a + b)
      | .neg a, .neg b => .pos (a + b) := by
  cases a <;> cases b <;> rfl

@[simp] lemma signedIndexMul_pos_pos (a b : ℕ+) :
    signedIndexMul (.pos a) (.pos b) = .pos (a + b) := rfl
@[simp] lemma signedIndexMul_pos_neg (a b : ℕ+) :
    signedIndexMul (.pos a) (.neg b) = .neg (a + b) := rfl
@[simp] lemma signedIndexMul_neg_pos (a b : ℕ+) :
    signedIndexMul (.neg a) (.pos b) = .neg (a + b) := rfl
@[simp] lemma signedIndexMul_neg_neg (a b : ℕ+) :
    signedIndexMul (.neg a) (.neg b) = .pos (a + b) := rfl

@[simp, grind =]
lemma signedIndexMul_abs (a b : SignedIndex) : (signedIndexMul a b).abs = a.abs + b.abs := by
  cases a <;> cases b <;> rfl

lemma signedIndexRingSign_signedIndexMul (R : Type*) [CommRing R] (a b : SignedIndex) :
    signedIndexRingSign R (signedIndexMul a b) =
      signedIndexRingSign R a * signedIndexRingSign R b := by
  cases a <;> cases b <;> simp [signedIndexMul, signedIndexRingSign_def]

/-- Harmonic stuffle product $u * v$ on lists of signed indices (`List SignedIndex`). -/
def signedStuffle : List SignedIndex → List SignedIndex → List (List SignedIndex)
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
      (signedStuffle u (b :: v)).map (a :: ·) ++
        ((signedStuffle (a :: u) v).map (b :: ·) ++
          (signedStuffle u v).map (signedIndexMul a b :: ·))

lemma signedStuffle_def (u v : List SignedIndex) :
    signedStuffle u v = match u, v with
      | [], v => [v]
      | u, [] => [u]
      | a :: u, b :: v =>
          (signedStuffle u (b :: v)).map (a :: ·) ++
            ((signedStuffle (a :: u) v).map (b :: ·) ++
              (signedStuffle u v).map (signedIndexMul a b :: ·)) := by
  rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, v⟩ <;> simp [signedStuffle]

lemma signedStuffle_nil_right (u : List SignedIndex) : signedStuffle u [] = [u] := by
  cases u <;> simp [signedStuffle]

lemma signedStuffle_cons_cons (a : SignedIndex) (u : List SignedIndex)
    (b : SignedIndex) (v : List SignedIndex) :
    signedStuffle (a :: u) (b :: v) =
      (signedStuffle u (b :: v)).map (a :: ·) ++
        ((signedStuffle (a :: u) v).map (b :: ·) ++
          (signedStuffle u v).map (signedIndexMul a b :: ·)) := by
  simp [signedStuffle]

private lemma weight_mem_signedStuffle_aux :
    ∀ (n : ℕ) (u v w : List SignedIndex), u.length + v.length ≤ n →
      w ∈ signedStuffle u v → SignedIndex.weight w = SignedIndex.weight u + SignedIndex.weight v
  | 0, [], [], w, _, hw => by simp only [signedStuffle, List.mem_singleton] at hw; subst hw; simp
  | 0, _ :: _, _, _, h, _ => by simp at h
  | 0, _, _ :: _, _, h, _ => by simp at h
  | n + 1, [], v, w, _, hw => by simp only [signedStuffle, List.mem_singleton] at hw; subst hw; simp
  | n + 1, a :: u, [], w, _, hw => by
    simp only [signedStuffle, List.mem_singleton] at hw; subst hw; simp
  | n + 1, a :: u, b :: v, w, hlen, hw => by
    simp only [signedStuffle, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have := weight_mem_signedStuffle_aux n u (b :: v) w' (by simp at hlen ⊢; omega) hw'
      simp only [SignedIndex.weight_cons] at this ⊢; omega
    · have := weight_mem_signedStuffle_aux n (a :: u) v w' (by simp at hlen ⊢; omega) hw'
      simp only [SignedIndex.weight_cons] at this ⊢; omega
    · have := weight_mem_signedStuffle_aux n u v w' (by simp at hlen ⊢; omega) hw'
      simp only [SignedIndex.weight_cons, signedIndexMul_abs] at this ⊢; omega

/-- Every term appearing in `signedStuffle u v` has weight
`SignedIndex.weight u + SignedIndex.weight v`. -/
theorem weight_mem_signedStuffle {u v w : List SignedIndex} (hw : w ∈ signedStuffle u v) :
    SignedIndex.weight w = SignedIndex.weight u + SignedIndex.weight v :=
  weight_mem_signedStuffle_aux (u.length + v.length) u v w le_rfl hw

private noncomputable def eulerSingleTerm (K : Type*) [Field K] (x : SignedIndex) (m : ℕ) : K :=
  ((signedIndexRingSign K x) ^ m) / ((m : K) ^ (x.abs : ℕ))

private lemma eulerSingleTerm_mul (K : Type*) [Field K] (a b : SignedIndex) (m : ℕ) :
    eulerSingleTerm K a m * eulerSingleTerm K b m = eulerSingleTerm K (signedIndexMul a b) m := by
  simp only [eulerSingleTerm, signedIndexRingSign_signedIndexMul, signedIndexMul_abs,
    mul_pow, pow_add, div_mul_div_comm]

private def descTupleTail {B d : ℕ} (t : DescBoundedTuple B (d + 1)) : DescBoundedTuple (t.1 0) d :=
  ⟨fun j ↦ t.1 j.succ, fun _ _ hij ↦ t.2.1 (Fin.succ_lt_succ_iff.mpr hij),
    fun j ↦ ⟨(t.2.2 j.succ).1, t.2.1 (Fin.succ_pos j)⟩⟩

private def descTupleCons {B d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmB : m < B)
    (t : DescBoundedTuple m d) : DescBoundedTuple B (d + 1) :=
  ⟨Fin.cons m t.1,
    by
      intro i j hij
      rcases i with ⟨_ | i', hi'⟩ <;> rcases j with ⟨_ | j', hj'⟩
      · exact absurd hij (lt_irrefl _)
      · exact (t.2.2 ⟨j', by omega⟩).2
      · simp at hij
      · exact t.2.1 (Fin.mk_lt_mk.mpr (by simp at hij; omega)),
    by
      intro i
      rcases i with ⟨_ | i', hi'⟩
      · exact ⟨hm0, hmB⟩
      · exact ⟨(t.2.2 ⟨i', by omega⟩).1, lt_trans (t.2.2 ⟨i', by omega⟩).2 hmB⟩⟩

private lemma descTruncatedEulerSum_cons (K : Type*) [Field K] (B : ℕ) (a : SignedIndex)
    (u : List SignedIndex) :
    descTruncatedEulerSum K B (a :: u) =
      ∑ m ∈ Finset.Ioo 0 B, eulerSingleTerm K a m * descTruncatedEulerSum K m u := by
  rw [descTruncatedEulerSum_def]; simp_rw [descTruncatedEulerSum_def, Finset.mul_sum]
  have hrhs :
      (∑ x ∈ Finset.Ioo 0 B, ∑ i : DescBoundedTuple x u.length,
        eulerSingleTerm K a x *
          ∏ j : Fin u.length, ((signedIndexRingSign K u[j]) ^ (i.1 j)) /
            ((i.1 j : K) ^ (u[j].abs : ℕ))) =
      ∑ p ∈ (Finset.Ioo 0 B).sigma
          (fun m ↦ (Finset.univ : Finset (DescBoundedTuple m u.length))),
        eulerSingleTerm K a p.1 *
          ∏ j : Fin u.length, ((signedIndexRingSign K u[j]) ^ (p.2.1 j)) /
            ((p.2.1 j : K) ^ (u[j].abs : ℕ)) := by
    rw [Finset.sum_sigma]
  rw [hrhs]
  refine Finset.sum_bij (fun t _ ↦ ⟨t.1 0, descTupleTail t⟩)
    (fun t _ ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_univ, and_true]
      exact t.2.2 0)
    (fun t₁ _ t₂ _ h ↦ ?_)
    (fun ⟨m, t⟩ hmt ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_univ, and_true] at hmt
      refine ⟨descTupleCons m hmt.1 hmt.2 t, Finset.mem_univ _, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ by
        rcases i with ⟨_ | i', hi'⟩ <;> rfl))))
    (fun t _ ↦ Fin.prod_univ_succ _)
  have hm : t₁.1 0 = t₂.1 0 := congrArg Sigma.fst h
  have htail : HEq (descTupleTail t₁) (descTupleTail t₂) := (Sigma.mk.inj_iff.mp h).2
  apply Subtype.ext; funext i
  rcases i with ⟨_ | j', hj'⟩
  · exact hm
  · simp only [List.length_cons] at hj'
    have h1 : ∀ (m₁ m₂ : ℕ) (hmEq : m₁ = m₂) (s₁ : DescBoundedTuple m₁ u.length)
        (s₂ : DescBoundedTuple m₂ u.length),
        HEq s₁ s₂ → s₁.1 ⟨j', by omega⟩ = s₂.1 ⟨j', by omega⟩ := by
      rintro m₁ _ rfl s₁ s₂ hs; rw [eq_of_heq hs]
    exact h1 _ _ hm _ _ htail

private lemma sum_Ioo_prod_lt_eq (K : Type*) [Field K] (B : ℕ) (a b : SignedIndex)
    (u v : List SignedIndex) :
    (∑ p ∈ (Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter (fun p ↦ p.2 < p.1),
      (eulerSingleTerm K a p.1 * descTruncatedEulerSum K p.1 u) *
        (eulerSingleTerm K b p.2 * descTruncatedEulerSum K p.2 v)) =
      ∑ m₁ ∈ Finset.Ioo 0 B, eulerSingleTerm K a m₁ *
        (descTruncatedEulerSum K m₁ u * descTruncatedEulerSum K m₁ (b :: v)) := by
  calc
    (∑ p ∈ (Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter (fun p ↦ p.2 < p.1),
      (eulerSingleTerm K a p.1 * descTruncatedEulerSum K p.1 u) *
        (eulerSingleTerm K b p.2 * descTruncatedEulerSum K p.2 v))
      = ∑ p ∈ (Finset.Ioo 0 B).sigma (fun m₁ ↦ (Finset.Ioo 0 B).filter (fun m₂ ↦ m₂ < m₁)),
          (eulerSingleTerm K a p.1 * descTruncatedEulerSum K p.1 u) *
            (eulerSingleTerm K b p.2 * descTruncatedEulerSum K p.2 v) := by
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
            (fun p hp ↦ by
              simp only [Finset.mem_filter, Finset.mem_product] at hp
              simp only [Finset.mem_sigma, Finset.mem_filter]
              exact ⟨hp.1.1, hp.1.2, hp.2⟩)
            (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
            (fun ⟨m₁, m₂⟩ hm ↦ by
              simp only [Finset.mem_sigma, Finset.mem_filter] at hm
              exact ⟨(m₁, m₂), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
    _ = ∑ m₁ ∈ Finset.Ioo 0 B,
          ∑ m₂ ∈ (Finset.Ioo 0 B).filter (fun m₂ ↦ m₂ < m₁),
            (eulerSingleTerm K a m₁ * descTruncatedEulerSum K m₁ u) *
              (eulerSingleTerm K b m₂ * descTruncatedEulerSum K m₂ v) :=
          Finset.sum_sigma _ _ _
    _ = ∑ m₁ ∈ Finset.Ioo 0 B, eulerSingleTerm K a m₁ *
          (descTruncatedEulerSum K m₁ u * descTruncatedEulerSum K m₁ (b :: v)) := by
          refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
          simp only [Finset.mem_Ioo] at hm₁
          rw [descTruncatedEulerSum_cons K m₁ b v, Finset.mul_sum, Finset.mul_sum]
          have hflt : (Finset.Ioo 0 B).filter (fun m₂ ↦ m₂ < m₁) = Finset.Ioo 0 m₁ := by
            ext m₂; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
          rw [hflt]; exact Finset.sum_congr rfl fun m₂ _ ↦ by ring

private lemma descTruncatedEulerSum_mul_eq_sum_signedStuffle_aux (K : Type*) [Field K] :
    ∀ (n : ℕ) (B : ℕ) (u v : List SignedIndex), u.length + v.length ≤ n →
      descTruncatedEulerSum K B u * descTruncatedEulerSum K B v =
        ((signedStuffle u v).map (descTruncatedEulerSum K B)).sum
  | 0, B, [], [], _ => by simp [signedStuffle]
  | 0, _, _ :: _, _, h => by simp at h
  | 0, _, _, _ :: _, h => by simp at h
  | n + 1, B, [], v, _ => by simp [signedStuffle]
  | n + 1, B, a :: u, [], _ => by simp [signedStuffle]
  | n + 1, B, a :: u, b :: v, hlen => by
    simp only [signedStuffle, List.map_append, List.map_map, List.sum_append]
    rw [descTruncatedEulerSum_cons K B a u, descTruncatedEulerSum_cons K B b v,
      Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : (Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B) =
        ((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.2 < p.1) ∪
          (((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.1 < p.2) ∪
            ((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.1 = p.2)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hp ↦ ?_, by rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp⟩
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inr (Or.inl ⟨hp, h1⟩)
      · exact Or.inr (Or.inr ⟨hp, h2⟩)
      · exact Or.inl ⟨hp, h3⟩
    have hd1 : Disjoint ((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.2 < p.1)
        (((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.1 < p.2) ∪
          ((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.1 = p.2)) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_filter, Finset.mem_union]
      rintro p ⟨_, h1⟩ (⟨_, h2⟩ | ⟨_, h3⟩) <;> omega
    have hd2 : Disjoint ((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.1 < p.2)
        ((Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter fun p ↦ p.1 = p.2) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_filter]; rintro p ⟨_, h1⟩ ⟨_, h2⟩; omega
    have hpull : ∀ (x : SignedIndex) (l : List (List SignedIndex)),
        (∑ m ∈ Finset.Ioo 0 B, eulerSingleTerm K x m *
          (l.map (descTruncatedEulerSum K m)).sum) =
        (l.map fun w ↦ descTruncatedEulerSum K B (x :: w)).sum := by
      intro x l
      simp_rw [descTruncatedEulerSum_cons K B x]
      induction l with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, sum_Ioo_prod_lt_eq]
    simp_rw [descTruncatedEulerSum_mul_eq_sum_signedStuffle_aux K n _ u (b :: v)
      (by simp at hlen ⊢; omega)]
    rw [hpull]
    congr 1
    have hswap : (∑ p ∈ (Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter (fun p ↦ p.1 < p.2),
        (eulerSingleTerm K a p.1 * descTruncatedEulerSum K p.1 u) *
          (eulerSingleTerm K b p.2 * descTruncatedEulerSum K p.2 v)) =
        ∑ p ∈ (Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter (fun p ↦ p.2 < p.1),
          (eulerSingleTerm K b p.1 * descTruncatedEulerSum K p.1 v) *
            (eulerSingleTerm K a p.2 * descTruncatedEulerSum K p.2 u) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
          exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
        (fun _ _ ↦ by ring)
    rw [hswap, sum_Ioo_prod_lt_eq]
    simp_rw [mul_comm (descTruncatedEulerSum K _ v),
      descTruncatedEulerSum_mul_eq_sum_signedStuffle_aux K n _ (a :: u) v
        (by simp at hlen ⊢; omega)]
    rw [hpull]
    congr 1
    have h3 : (∑ p ∈ (Finset.Ioo 0 B ×ˢ Finset.Ioo 0 B).filter (fun p ↦ p.1 = p.2),
        (eulerSingleTerm K a p.1 * descTruncatedEulerSum K p.1 u) *
          (eulerSingleTerm K b p.2 * descTruncatedEulerSum K p.2 v)) =
        ∑ m ∈ Finset.Ioo 0 B, eulerSingleTerm K (signedIndexMul a b) m *
          (descTruncatedEulerSum K m u * descTruncatedEulerSum K m v) := by
      refine Finset.sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h (by
          have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2; omega))
        (fun m hm ↦ ⟨(m, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, rfl⟩, rfl⟩)
        (fun p hp ↦ by have he := (Finset.mem_filter.mp hp).2; rw [he, ← eulerSingleTerm_mul]; ring)
    rw [h3]
    simp_rw [descTruncatedEulerSum_mul_eq_sum_signedStuffle_aux K n _ u v
      (by simp at hlen ⊢; omega)]
    exact hpull _ _

/-- Harmonic stuffle product for finite Euler sums:
$\zeta_{\mathcal{A}}(\mathbf{u})\,\zeta_{\mathcal{A}}(\mathbf{v}) =
\sum_{\mathbf{w} \in \mathbf{u} * \mathbf{v}} \zeta_{\mathcal{A}}(\mathbf{w})$. -/
theorem finiteEulerSum_mul_eq_sum_signedStuffle (u v : List SignedIndex) :
    finiteEulerSum u * finiteEulerSum v =
      ((signedStuffle u v).map finiteEulerSum).sum := by
  rw [finiteEulerSum_def, finiteEulerSum_def, ← map_mul]
  have hsum : ((signedStuffle u v).map finiteEulerSum).sum =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        ((signedStuffle u v).map (descTruncatedEulerSum (ZMod p.1) p.1)).sum := by
    induction (signedStuffle u v) with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, ih, finiteEulerSum_def, ← map_add]
      rfl
  rw [hsum]; congr 1; funext p; let : Fact p.1.Prime := ⟨p.2⟩
  exact descTruncatedEulerSum_mul_eq_sum_signedStuffle_aux (ZMod p.1) (u.length + v.length)
    p.1 u v le_rfl

/-- Multiplication of weight subspaces of finite Euler sums:
$\mathsf{FES}_{w_1} \cdot \mathsf{FES}_{w_2} \subseteq \mathsf{FES}_{w_1 + w_2}$. -/
theorem fesSubspace_mul_mem {w₁ w₂ : ℕ} {x y : KanekoZagierRing}
    (hx : x ∈ fesSubspace w₁) (hy : y ∈ fesSubspace w₂) :
    x * y ∈ fesSubspace (w₁ + w₂) := by
  rw [fesSubspace_def] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨su, hwu, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨sv, hwv, rfl⟩
      rw [finiteEulerSum_mul_eq_sum_signedStuffle]
      have hmem_list : ∀ l : List (List SignedIndex),
          (∀ w ∈ l, SignedIndex.weight w = w₁ + w₂) →
          (l.map finiteEulerSum).sum ∈
            Submodule.span ℚ {x : KanekoZagierRing |
              ∃ s : List SignedIndex, SignedIndex.weight s = w₁ + w₂ ∧ finiteEulerSum s = x} := by
        intro l
        induction l with
        | nil => intro _; exact Submodule.zero_mem _
        | cons w ws ih =>
          intro hwl
          simp only [List.map_cons, List.sum_cons]
          refine Submodule.add_mem _ ?_ (ih fun w' hw' ↦ hwl w' (List.mem_cons_of_mem w hw'))
          exact Submodule.subset_span ⟨w, hwl w (List.mem_cons_self ..), rfl⟩
      exact hmem_list _ fun w hw ↦ by rw [weight_mem_signedStuffle hw, hwu, hwv]
    | zero => simp
    | add a b _ _ iha ihb => rw [mul_add]; exact Submodule.add_mem _ iha ihb
    | smul c a _ iha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c iha
  | zero => simp
  | add a b _ _ iha ihb => rw [add_mul]; exact Submodule.add_mem _ iha ihb
  | smul c a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c iha

/-! #### Reversal Formula for Finite Euler Sums -/

/-- Number of negative (barred) indices in a `List SignedIndex`. -/
def signedNegCount : List SignedIndex → ℕ
  | [] => 0
  | .pos _ :: rest => signedNegCount rest
  | .neg _ :: rest => signedNegCount rest + 1

@[simp, grind =] lemma signedNegCount_nil : signedNegCount [] = 0 := rfl
@[simp, grind =] lemma signedNegCount_pos_cons (a : ℕ+) (s : List SignedIndex) :
    signedNegCount (.pos a :: s) = signedNegCount s := rfl
@[simp, grind =] lemma signedNegCount_neg_cons (a : ℕ+) (s : List SignedIndex) :
    signedNegCount (.neg a :: s) = signedNegCount s + 1 := rfl

lemma signedNegCount_append (s₁ s₂ : List SignedIndex) :
    signedNegCount (s₁ ++ s₂) = signedNegCount s₁ + signedNegCount s₂ := by
  induction s₁ with | nil => simp | cons x s₁ ih => cases x <;> simp [ih]; omega

@[simp, grind =]
lemma signedNegCount_reverse (s : List SignedIndex) :
    signedNegCount s.reverse = signedNegCount s := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [List.reverse_cons, signedNegCount_append, ih]; cases x <;> simp

lemma signedNegCount_map_pos (s : List ℕ+) :
    signedNegCount (s.map SignedIndex.pos) = 0 := by
  induction s with | nil => rfl | cons _ s ih => simp [ih]

private lemma sum_fin_abs_eq_weight (s : List SignedIndex) :
    (∑ i : Fin s.length, (s[i].abs : ℕ)) = SignedIndex.weight s := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, SignedIndex.weight_cons]
    have h0 : ((x :: xs)[(0 : Fin (xs.length + 1))].abs : ℕ) = x.abs := rfl
    have hs : (∑ i : Fin xs.length, ((x :: xs)[i.succ].abs : ℕ)) = SignedIndex.weight xs := ih
    rw [h0, hs]

private lemma sum_fin_neg_eq_signedNegCount (s : List SignedIndex) :
    (∑ i : Fin s.length, match s[i] with | .pos _ => 0 | .neg _ => 1) = signedNegCount s := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    have h0 : (match (x :: xs)[(0 : Fin (xs.length + 1))] with | .pos _ => 0 | .neg _ => 1) =
        (match x with | .pos _ => 0 | .neg _ => 1) := rfl
    have hs : (∑ i : Fin xs.length, match (x :: xs)[i.succ] with | .pos _ => 0 | .neg _ => 1) =
        signedNegCount xs := ih
    rw [h0, hs]
    cases x <;> simp; omega

/-- Reversal identity for finite Euler sums (`Section 3`, lines 630, 634):
$$\zeta_{\mathcal{A}}(\overline{\mathbf{s}}) =
(-1)^{|\mathbf{s}| + \mathrm{neg}(\mathbf{s})} \zeta_{\mathcal{A}}(\mathbf{s}),$$
where $\overline{\mathbf{s}}$ is the reversed tuple `s.reverse`. -/
theorem finiteEulerSum_reverse (s : List SignedIndex) :
    finiteEulerSum s.reverse =
      ((-1 : ℚ) ^ (SignedIndex.weight s + signedNegCount s)) • finiteEulerSum s := by
  rw [finiteEulerSum_def, finiteEulerSum_def, rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_odd_prime fun p hp2ne ↦ ?_
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only at hp2ne ⊢
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2ne
  rw [descTruncatedEulerSum_def, descTruncatedEulerSum_def]
  let revFn {d₁ d₂ : ℕ} (hd : d₁ = d₂) (t : DescBoundedTuple p d₁) : DescBoundedTuple p d₂ :=
    ⟨fun j ↦ p - t.1 ⟨d₁ - 1 - j.1, by omega⟩,
      fun i j hij ↦ by
        have hij' : i.1 < j.1 := hij
        let idxJ : Fin d₁ := ⟨d₁ - 1 - j.1, by omega⟩
        let idxI : Fin d₁ := ⟨d₁ - 1 - i.1, by omega⟩
        have h1 := t.2.2 idxJ
        have h2 := t.2.2 idxI
        have h3 : t.1 idxI < t.1 idxJ :=
          t.2.1 (show idxJ < idxI from Fin.mk_lt_mk.mpr (by omega))
        dsimp only [idxJ, idxI] at h1 h2 h3 ⊢
        omega,
      fun j ↦ by have hj := t.2.2 ⟨d₁ - 1 - j.1, by omega⟩; dsimp only; omega⟩
  have hrev_inv : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (t : DescBoundedTuple p d₁),
      revFn hd.symm (revFn hd t) = t := by
    rintro d₁ _ rfl t
    refine Subtype.ext <| funext fun j ↦ ?_
    have hj_lt : j.1 < d₁ := j.2
    have hj2 : (t.1 j : ℕ) < p := (t.2.2 j).2
    dsimp only [revFn]
    have ht_eq : t.1 ⟨d₁ - 1 - (d₁ - 1 - j.1), by omega⟩ = t.1 j :=
      congrArg t.1 (Fin.ext (by dsimp only; omega))
    rw [ht_eq]
    exact Nat.sub_sub_self hj2.le
  let e : DescBoundedTuple p s.reverse.length ≃ DescBoundedTuple p s.length :=
    { toFun := revFn List.length_reverse, invFun := revFn List.length_reverse.symm,
      left_inv := hrev_inv List.length_reverse, right_inv := hrev_inv List.length_reverse.symm }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show ((((-1 : ℚ) ^ (SignedIndex.weight s + signedNegCount s)) : ℚ) : ZMod p) =
    (-1 : ZMod p) ^ (SignedIndex.weight s + signedNegCount s) by
    rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]]
  let ep : Fin s.reverse.length ≃ Fin s.length :=
    { toFun := fun j ↦ ⟨s.length - 1 - j.1, by have := j.2; simp at this; omega⟩,
      invFun := fun j ↦ ⟨s.length - 1 - j.1, by have := j.2; simp; omega⟩,
      left_inv := fun j ↦ Fin.ext (by dsimp only; have := j.2; simp at this; omega),
      right_inv := fun j ↦ Fin.ext (by dsimp only; have := j.2; omega) }
  have hterm : ∀ j : Fin s.reverse.length,
      ((signedIndexRingSign (ZMod p) s.reverse[j]) ^ (t.1 j)) /
        ((t.1 j : ZMod p) ^ (s.reverse[j].abs : ℕ)) =
      (-1 : ZMod p) ^ ((s[ep j].abs : ℕ) + (match s[ep j] with | .pos _ => 0 | .neg _ => 1)) *
        (((signedIndexRingSign (ZMod p) s[ep j]) ^ ((e t).1 (ep j))) /
          (((e t).1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))) := by
    intro j
    have hidx_rev : s.reverse[j] = s[ep j] := by simp [ep, List.getElem_reverse]
    have ht_lt : t.1 j < p := (t.2.2 j).2
    have he_val : (e t).1 (ep j) = p - t.1 j := by
      dsimp only [e, ep, revFn, Equiv.coe_fn_mk]
      have hlen : s.reverse.length = s.length := List.length_reverse
      have ht_eq : t.1 ⟨s.reverse.length - 1 - (s.length - 1 - j.1), by
          have := j.2; omega⟩ = t.1 j := by
        refine congrArg t.1 (Fin.ext ?_)
        dsimp only
        omega
      rw [ht_eq]
    rw [hidx_rev, he_val]
    have hinv_den : (((p - t.1 j : ℕ) : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹ =
        (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * (((t.1 j : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹) := by
      have hden_pow : (((p - t.1 j : ℕ) : ZMod p) ^ (s[ep j].abs : ℕ)) =
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * ((t.1 j : ZMod p) ^ (s[ep j].abs : ℕ)) := by
        rw [Nat.cast_sub ht_lt.le, ZMod.natCast_self, zero_sub, neg_eq_neg_one_mul, mul_pow]
      have hinv_neg : ((-1 : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹ = (-1 : ZMod p) ^ (s[ep j].abs : ℕ) :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow])
      rw [hden_pow, mul_inv_rev, mul_comm, hinv_neg]
    have hneg_sq : (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * (-1 : ZMod p) ^ (s[ep j].abs : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow]
    cases hsj : s[ep j] with
    | pos a =>
      have hinv_den' : (((p - t.1 j : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ =
          (-1 : ZMod p) ^ (a : ℕ) * (((t.1 j : ZMod p) ^ (a : ℕ))⁻¹) := by
        simpa [hsj] using hinv_den
      have hneg_sq' : (-1 : ZMod p) ^ (a : ℕ) * (-1 : ZMod p) ^ (a : ℕ) = 1 := by
        simpa [hsj] using hneg_sq
      simp only [signedIndexRingSign_def, SignedIndex.pos_abs, one_pow, add_zero, one_div,
        hinv_den', ← mul_assoc, hneg_sq', one_mul]
    | neg a =>
      have hinv_den' : (((p - t.1 j : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ =
          (-1 : ZMod p) ^ (a : ℕ) * (((t.1 j : ZMod p) ^ (a : ℕ))⁻¹) := by
        simpa [hsj] using hinv_den
      have hneg_pow :
          (-1 : ZMod p) ^ (p - t.1 j) = (-1 : ZMod p) ^ 1 * (-1 : ZMod p) ^ (t.1 j) := by
        have hp_neg : (-1 : ZMod p) ^ p = -1 := by
          obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hpOdd
          have hp_eq : (-1 : ZMod p) ^ p = (-1 : ZMod p) ^ (2 * k + 1) :=
            congrArg ((-1 : ZMod p) ^ ·) hk
          rw [hp_eq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        have h1 : (-1 : ZMod p) ^ (p - t.1 j) * (-1 : ZMod p) ^ (t.1 j) = -1 := by
          rw [← pow_add, show (p - t.1 j) + t.1 j = p by omega, hp_neg]
        have hsq : (-1 : ZMod p) ^ (t.1 j) * (-1 : ZMod p) ^ (t.1 j) = 1 := by
          rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow]
        calc (-1 : ZMod p) ^ (p - t.1 j)
            = ((-1 : ZMod p) ^ (t.1 j) * (-1 : ZMod p) ^ (t.1 j)) *
                (-1 : ZMod p) ^ (p - t.1 j) := by rw [hsq, one_mul]
          _ = (-1 : ZMod p) ^ (t.1 j) *
                ((-1 : ZMod p) ^ (p - t.1 j) * (-1 : ZMod p) ^ (t.1 j)) := by ring
          _ = (-1 : ZMod p) ^ 1 * (-1 : ZMod p) ^ (t.1 j) := by rw [h1]; ring
      have hneg_two : (-1 : ZMod p) ^ ((a : ℕ) * 2) = 1 := by
        rw [mul_comm, pow_mul, neg_one_sq, one_pow]
      simp only [signedIndexRingSign_def, SignedIndex.neg_abs, div_eq_mul_inv, hinv_den',
        hneg_pow]
      ring_nf
      rw [hneg_two, mul_one]
  have hprod :
      (∏ j : Fin s.reverse.length,
        ((signedIndexRingSign (ZMod p) s.reverse[j]) ^ (t.1 j)) /
          ((t.1 j : ZMod p) ^ (s.reverse[j].abs : ℕ))) =
      ∏ i : Fin s.length,
        (-1 : ZMod p) ^ ((s[i].abs : ℕ) + (match s[i] with | .pos _ => 0 | .neg _ => 1)) *
          (((signedIndexRingSign (ZMod p) s[i]) ^ ((e t).1 i)) /
            (((e t).1 i : ZMod p) ^ (s[i].abs : ℕ))) :=
    Fintype.prod_equiv ep _ _ hterm
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  · exact sum_fin_abs_eq_weight s
  · exact sum_fin_neg_eq_signedNegCount s

/-- Reversal identity on positive-index lists:
$\zeta_{\mathcal{A}}(s_d, \dots, s_1) =
(-1)^{s_1 + \dots + s_d} \zeta_{\mathcal{A}}(s_1, \dots, s_d)$. -/
theorem finiteEulerSum_reverse_map_pos (s : List ℕ+) :
    finiteEulerSum (s.reverse.map SignedIndex.pos) =
      ((-1 : ℚ) ^ SignedIndex.weight (s.map SignedIndex.pos)) •
        finiteEulerSum (s.map SignedIndex.pos) := by
  rw [List.map_reverse, finiteEulerSum_reverse, signedNegCount_map_pos, add_zero]


end FundamentalRelations

end Papers.arxiv_2403_18075
