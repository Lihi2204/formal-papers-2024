module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.Defs

/-!
# Factorization Bridge, Homogeneity, and Upper Bound for $\Delta_t(\langle a_1, a_2 \rangle)$

This module connects the intrinsic minimal-generator $t$-length and $t$-Delta sets (`tLengthSet`,
`tDeltaSetAt`, `tDeltaSet`), the tuple-indexed definitions (`tLengthSetTuple`, `tDeltaSetTuple`),
and the 2D pair parameterization (`pairFactorizations`, `pairLpNorm`) for numerical semigroups
$S = \langle a_1, a_2 \rangle$ of embedding dimension $2$. It also establishes:

1. Coordinate-free identification of any numerical semigroup $S$ of embedding dimension $2$ as
   `twoGenSemigroup a₁ a₂` with $1 < a_1 < a_2$ and $\gcd(a_1, a_2) = 1$.
2. Homogeneity relation $\|(m, n)\|_t = x \mu_t(n a_2 / x)$ and the global characterization
   $\mathrm{range}(x \mu_t) = \{\|(m, n)\|_t : m a_1 + n a_2 = x,\; m, n \ge 0\}$ (`paper.tex:L61`).
3. The upper bound $\Delta_t(\langle a_1, a_2 \rangle) \subseteq [0, a_2]$ for all
   $t \in [1, \infty]$ (`paper.tex:L45`), yielding the closure characterization of dullness.

## Source correspondence

- Section 1 (`paper.tex:L39-L45`): `tLengthSet_twoGenSemigroup_eq_pairLengthSet`,
  `tDeltaSet_twoGenSemigroup_eq_pairDeltaSet`, `tDeltaSet_twoGenSemigroup_subset_Icc`,
  `isDull_iff_closure_eq_Icc`, `exists_unique_twoGenSemigroup_of_embeddingDimension_eq_two`.
- Section 2 (`paper.tex:L61`): `pairLpNorm_eq_mul_muAt`, `image_Icc_mul_muAt_eq`.
-/

public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal

/-! ### 1. Pair Length and Delta Sets and Equivalence on $\langle a_1, a_2 \rangle$ -/

/-- The 2D pair $t$-length set $\{\|(m, n)\|_t : (m, n) \in Z(x)\}$ of $x$ in
$\langle a_1, a_2 \rangle$. -/
@[expose] noncomputable def pairLengthSet (t : ℝ≥0∞) (a₁ a₂ x : ℕ) : Set ℝ :=
  (fun p : ℕ × ℕ ↦ pairLpNorm t p.1 p.2) '' pairFactorizations a₁ a₂ x

/-- Membership characterization for `pairLengthSet`. -/
@[simp]
theorem mem_pairLengthSet_iff {t : ℝ≥0∞} {a₁ a₂ x : ℕ} {l : ℝ} :
    l ∈ pairLengthSet t a₁ a₂ x ↔
      ∃ p ∈ pairFactorizations a₁ a₂ x, pairLpNorm t p.1 p.2 = l := Iff.rfl

/-- The 2D pair $t$-Delta set of consecutive differences in `pairLengthSet t a₁ a₂ x`. -/
@[expose] noncomputable def pairDeltaSetAt (t : ℝ≥0∞) (a₁ a₂ x : ℕ) : Set ℝ :=
  {d : ℝ | ∃ l₁ ∈ pairLengthSet t a₁ a₂ x, ∃ l₂ ∈ pairLengthSet t a₁ a₂ x,
    l₁ < l₂ ∧ (∀ l ∈ pairLengthSet t a₁ a₂ x, l ≤ l₁ ∨ l₂ ≤ l) ∧ d = l₂ - l₁}

/-- Membership characterization for `pairDeltaSetAt`. -/
@[simp]
theorem mem_pairDeltaSetAt_iff {t : ℝ≥0∞} {a₁ a₂ x : ℕ} {d : ℝ} :
    d ∈ pairDeltaSetAt t a₁ a₂ x ↔
      ∃ l₁ ∈ pairLengthSet t a₁ a₂ x, ∃ l₂ ∈ pairLengthSet t a₁ a₂ x,
        l₁ < l₂ ∧ (∀ l ∈ pairLengthSet t a₁ a₂ x, l ≤ l₁ ∨ l₂ ≤ l) ∧ d = l₂ - l₁ := Iff.rfl

/-- The 2D pair semigroup $t$-Delta set $\bigcup_{x \in \langle a_1, a_2 \rangle} \Delta_t(x)$. -/
noncomputable def pairDeltaSet (t : ℝ≥0∞) (a₁ a₂ : ℕ) : Set ℝ :=
  ⋃ x ∈ twoGenSemigroup a₁ a₂, pairDeltaSetAt t a₁ a₂ x

/-- Membership characterization for `pairDeltaSet`. -/
@[simp]
theorem mem_pairDeltaSet_iff {t : ℝ≥0∞} {a₁ a₂ : ℕ} {d : ℝ} :
    d ∈ pairDeltaSet t a₁ a₂ ↔
      ∃ x ∈ twoGenSemigroup a₁ a₂, d ∈ pairDeltaSetAt t a₁ a₂ x := by
  simp [pairDeltaSet]

private lemma withLp_norm_equiv (t : ℝ≥0∞) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) :
    ‖WithLp.toLp t (v ∘ e)‖ = ‖WithLp.toLp t v‖ := by
  rcases t.trichotomy with rfl | rfl | ht
  · rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    congr 1
    refine Finset.card_bij (fun a _ ↦ e a) ?_ ?_ ?_
    · intro a ha
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.comp_apply] at ha ⊢
      exact ha
    · intro a₁ _ a₂ _ h
      exact e.injective h
    · intro b hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.comp_apply,
        e.apply_symm_apply] at hb ⊢
      exact hb
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact e.iSup_comp (g := fun b ↦ ‖v b‖)
  · rw [PiLp.norm_eq_sum ht, PiLp.norm_eq_sum ht]
    congr 1
    exact Equiv.sum_comp e (fun b ↦ ‖v b‖ ^ t.toReal)

private lemma withLp_fin_two_norm_eq_pairLpNorm (t : ℝ≥0∞) (v : Fin 2 → ℝ) :
    ‖WithLp.toLp t v‖ = pairLpNorm t (v 0) (v 1) := by
  rw [pairLpNorm_def]
  rcases t.trichotomy with rfl | rfl | ht
  · rw [PiLp.norm_eq_card, WithLp.prod_norm_eq_card]
    simp only [Set.toFinite_toFinset, Set.toFinset_ofPred, Finset.card_eq_sum_ones,
      Finset.sum_filter, Fin.sum_univ_two, WithLp.toLp_fst, WithLp.toLp_snd]
    push_cast
    congr 1
    · by_cases h0 : ‖v 0‖ = 0
      · simp [h0]
      · simp
    · by_cases h1 : ‖v 1‖ = 0
      · simp [h1]
      · simp
  · rw [PiLp.norm_eq_ciSup, WithLp.prod_norm_eq_sup]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun i ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le
        (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ ‖v i‖)) 0)
        (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ ‖v i‖)) 1)
  · rw [PiLp.norm_eq_sum ht, WithLp.prod_norm_eq_add ht, Fin.sum_univ_two]
    rfl

/-- Equivalence of `tLengthSetTuple t ![a₁, a₂] x` and `pairLengthSet t a₁ a₂ x`. -/
theorem tLengthSetTuple_pair_eq_pairLengthSet (t : ℝ≥0∞) (a₁ a₂ x : ℕ) :
    tLengthSetTuple t ![a₁, a₂] x = pairLengthSet t a₁ a₂ x := by
  ext l
  simp only [mem_tLengthSetTuple_iff, mem_pairLengthSet_iff,
    AddSubmonoid.mem_tupleFactorizations_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_pairFactorizations_iff, Prod.exists]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, f 1, hf, ?_⟩
    rw [tupleFactLpNorm_def]
    exact (withLp_fin_two_norm_eq_pairLpNorm t (fun i ↦ (f i : ℝ))).symm
  · rintro ⟨m, n, hmn, rfl⟩
    refine ⟨![m, n], hmn, ?_⟩
    rw [tupleFactLpNorm_def]
    simpa using withLp_fin_two_norm_eq_pairLpNorm t (fun i : Fin 2 ↦ ((![m, n] i : ℕ) : ℝ))

/-- For coprime $1 < a_1 < a_2$, the intrinsic $t$-length set of $x$ in $\langle a_1, a_2 \rangle$
coincides with `pairLengthSet t a₁ a₂ x` (`paper.tex:L39-L41`). -/
theorem tLengthSet_twoGenSemigroup_eq_pairLengthSet {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) (t : ℝ≥0∞) (x : ℕ) :
    tLengthSet t (twoGenSemigroup a₁ a₂) x = pairLengthSet t a₁ a₂ x := by
  classical
  let S := twoGenSemigroup a₁ a₂
  have hmin : S.minimalGenerators = {a₁, a₂} := minimalGenerators_twoGenSemigroup ha₁ ha hcop
  have ha₁_mem : a₁ ∈ S.minimalGenerators := hmin ▸ Set.mem_insert a₁ {a₂}
  have ha₂_mem : a₂ ∈ S.minimalGenerators := hmin ▸ Set.mem_insert_of_mem a₁ rfl
  let _ : Fintype S.minimalGenerators := S.finite_minimalGenerators.fintype
  let e : Fin 2 ≃ S.minimalGenerators :=
    { toFun := ![⟨a₁, ha₁_mem⟩, ⟨a₂, ha₂_mem⟩]
      invFun := fun g ↦ if g.1 = a₁ then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [ha.ne']
      right_inv := fun g ↦ by
        have hg : g.1 = a₁ ∨ g.1 = a₂ := by
          have hmem : g.1 ∈ ({a₁, a₂} : Set ℕ) := hmin ▸ g.2
          simpa using hmem
        rcases hg with hg1 | hg2
        · apply Subtype.ext
          simp [hg1]
        · apply Subtype.ext
          simp [hg2, ha.ne'] }
  ext l
  simp only [mem_tLengthSet_iff, mem_pairLengthSet_iff, AddSubmonoid.mem_factorizations_iff,
    mem_pairFactorizations_iff, Prod.exists]
  constructor
  · rintro ⟨u, ⟨hsupp, hsum⟩, rfl⟩
    have hsub : u.support ⊆ ({a₁, a₂} : Finset ℕ) := by
      intro z hz
      have hz' : z ∈ ({a₁, a₂} : Set ℕ) := hmin ▸ hsupp hz
      simpa using hz'
    have hsum_pair : ∑ z ∈ u.support, u z * z = u a₁ * a₁ + u a₂ * a₂ := by
      calc
        ∑ z ∈ u.support, u z * z = ∑ z ∈ ({a₁, a₂} : Finset ℕ), u z * z := by
          refine Finset.sum_subset hsub ?_
          intro z _ hz
          rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
        _ = u a₁ * a₁ + u a₂ * a₂ := Finset.sum_pair ha.ne
    have hsum_eq : u a₁ * a₁ + u a₂ * a₂ = x := by
      rw [← hsum_pair]
      exact hsum
    refine ⟨u a₁, u a₂, hsum_eq, ?_⟩
    rw [factLpNorm_eq_norm]
    have heq := withLp_norm_equiv t e (fun g : S.minimalGenerators ↦ (u g.1 : ℝ))
    have hpair := withLp_fin_two_norm_eq_pairLpNorm t
      ((fun g : S.minimalGenerators ↦ (u g.1 : ℝ)) ∘ e)
    dsimp [e] at hpair
    exact (heq.symm.trans hpair).symm
  · rintro ⟨m, n, hmn, rfl⟩
    let u : ℕ →₀ ℕ := Finsupp.single a₁ m + Finsupp.single a₂ n
    have hua₁ : u a₁ = m := by simp [u, ha.ne]
    have hua₂ : u a₂ = n := by simp [u, ha.ne']
    have hsupp : (u.support : Set ℕ) ⊆ S.minimalGenerators := by
      rw [hmin]
      intro z hz
      have hz' : z ∈ Finsupp.support (Finsupp.single a₁ m) ∪
          Finsupp.support (Finsupp.single a₂ n) := Finsupp.support_add hz
      rcases Finset.mem_union.mp hz' with h1 | h2
      · left
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      · right
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
    have hsum : u.sum (fun z c ↦ c * z) = x := by
      have hsub : u.support ⊆ ({a₁, a₂} : Finset ℕ) := by
        intro z hz
        have hz' : z ∈ ({a₁, a₂} : Set ℕ) := hmin ▸ hsupp hz
        simpa using hz'
      change ∑ z ∈ u.support, u z * z = x
      calc
        ∑ z ∈ u.support, u z * z = ∑ z ∈ ({a₁, a₂} : Finset ℕ), u z * z := by
          refine Finset.sum_subset hsub ?_
          intro z _ hz
          rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
        _ = u a₁ * a₁ + u a₂ * a₂ := Finset.sum_pair ha.ne
        _ = x := by rw [hua₁, hua₂, hmn]
    refine ⟨u, ⟨hsupp, hsum⟩, ?_⟩
    rw [factLpNorm_eq_norm]
    have heq := withLp_norm_equiv t e (fun g : S.minimalGenerators ↦ (u g.1 : ℝ))
    have hpair := withLp_fin_two_norm_eq_pairLpNorm t
      ((fun g : S.minimalGenerators ↦ (u g.1 : ℝ)) ∘ e)
    rw [← heq, hpair]
    dsimp [e]
    rw [hua₁, hua₂]

/-- For coprime $1 < a_1 < a_2$, `tDeltaSetAt` on $\langle a_1, a_2 \rangle$ equals
`pairDeltaSetAt`. -/
theorem tDeltaSetAt_twoGenSemigroup_eq_pairDeltaSetAt {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) (t : ℝ≥0∞) (x : ℕ) :
    tDeltaSetAt t (twoGenSemigroup a₁ a₂) x = pairDeltaSetAt t a₁ a₂ x := by
  ext d
  simp only [mem_tDeltaSetAt_iff, mem_pairDeltaSetAt_iff,
    tLengthSet_twoGenSemigroup_eq_pairLengthSet ha₁ ha hcop t x]

/-- For coprime $1 < a_1 < a_2$, `tDeltaSet` on $\langle a_1, a_2 \rangle$ equals `pairDeltaSet`. -/
theorem tDeltaSet_twoGenSemigroup_eq_pairDeltaSet {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) (t : ℝ≥0∞) :
    tDeltaSet t (twoGenSemigroup a₁ a₂) = pairDeltaSet t a₁ a₂ := by
  ext d
  simp only [mem_tDeltaSet_iff, mem_pairDeltaSet_iff,
    tDeltaSetAt_twoGenSemigroup_eq_pairDeltaSetAt ha₁ ha hcop t]

/-- Every numerical semigroup $S$ with embedding dimension $2$ is of the form
`twoGenSemigroup a₁ a₂` with $1 < a_1 < a_2$ and $\gcd(a_1, a_2) = 1$. -/
theorem exists_unique_twoGenSemigroup_of_embeddingDimension_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension = 2) :
    ∃ a₁ a₂ : ℕ, 1 < a₁ ∧ a₁ < a₂ ∧ a₁.Coprime a₂ ∧ S = twoGenSemigroup a₁ a₂ := by
  rw [AddSubmonoid.embeddingDimension_def] at he
  obtain ⟨u, v, huv_ne, hmin⟩ := Set.ncard_eq_two.mp he
  have hne_top : S ≠ ⊤ := by
    intro htop
    have h1 : S.embeddingDimension = 1 := htop ▸ AddSubmonoid.embeddingDimension_top
    rw [AddSubmonoid.embeddingDimension_def] at h1
    omega
  have hgt1 : ∀ g ∈ S.minimalGenerators, 1 < g := by
    intro g hg
    have hg0 : 0 < g := ((AddSubmonoid.isMinimalGenerator_iff S g).mp hg).2.1
    by_contra! hle
    have hg1 : g = 1 := by omega
    have h1S : (1 : ℕ) ∈ S := hg1 ▸ AddSubmonoid.minimalGenerators_subset S hg
    exact hne_top (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1S n)
  have hu1 : 1 < u := hgt1 u (hmin ▸ Set.mem_insert u {v})
  have hv1 : 1 < v := hgt1 v (hmin ▸ Set.mem_insert_of_mem u rfl)
  have hclos : AddSubmonoid.closure ({u, v} : Set ℕ) = S := by
    rw [← hmin, AddSubmonoid.closure_minimalGenerators]
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · have hcop : u.Coprime v :=
      (AddSubmonoid.isNumericalSemigroup_closure_pair_iff u v).mp (hclos ▸ hS)
    exact ⟨u, v, hu1, hlt, hcop, hclos.symm⟩
  · have hpair : ({u, v} : Set ℕ) = {v, u} := Set.pair_comm u v
    have hclos' : AddSubmonoid.closure ({v, u} : Set ℕ) = S := hpair ▸ hclos
    have hcop : v.Coprime u :=
      (AddSubmonoid.isNumericalSemigroup_closure_pair_iff v u).mp (hclos' ▸ hS)
    exact ⟨v, u, hv1, hgt, hcop, hclos'.symm⟩

/-! ### 2. Homogeneity and Global Characterization via $\mu_t$ (`paper.tex:L61`) -/

/-- Positive homogeneity of `pairLpNorm` for $t \in [1, \infty]$ and $c \ge 0$. -/
theorem pairLpNorm_mul_of_nonneg {t : ℝ≥0∞} (ht : 1 ≤ t) {c : ℝ} (hc : 0 ≤ c) (m n : ℝ) :
    pairLpNorm t (c * m) (c * n) = c * pairLpNorm t m n := by
  have _ : Fact (1 ≤ t) := ⟨ht⟩
  rw [pairLpNorm_def, pairLpNorm_def]
  have hsmul : WithLp.toLp t (c * m, c * n) = c • WithLp.toLp t (m, n) :=
    WithLp.ofLp_injective t rfl
  rw [hsmul, norm_smul, Real.norm_of_nonneg hc]

/-- Coordinate monotonicity of `pairLpNorm` on nonnegative pairs for $t \in [1, \infty]$. -/
theorem pairLpNorm_mono {t : ℝ≥0∞} (ht : 1 ≤ t) {m₁ n₁ m₂ n₂ : ℝ}
    (hm0 : 0 ≤ m₁) (hn0 : 0 ≤ n₁) (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    pairLpNorm t m₁ n₁ ≤ pairLpNorm t m₂ n₂ := by
  rw [pairLpNorm_def, pairLpNorm_def]
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      abs_of_nonneg hm0, abs_of_nonneg hn0, abs_of_nonneg (hm0.trans hm),
      abs_of_nonneg (hn0.trans hn)]
    exact max_le_max hm hn
  · have ht_pos : 0 < t.toReal :=
      ENNReal.toReal_pos (pos_of_gt (lt_of_lt_of_le zero_lt_one ht)).ne' ht_top
    rw [WithLp.prod_norm_eq_add ht_pos, WithLp.prod_norm_eq_add ht_pos]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      abs_of_nonneg hm0, abs_of_nonneg hn0, abs_of_nonneg (hm0.trans hm),
      abs_of_nonneg (hn0.trans hn)]
    gcongr

/-- Evaluation of `pairLpNorm` on the first axis for $t \in [1, \infty]$ and $c \ge 0$. -/
theorem pairLpNorm_fst_zero {t : ℝ≥0∞} (ht : 1 ≤ t) {c : ℝ} (hc : 0 ≤ c) :
    pairLpNorm t c 0 = c := by
  rw [pairLpNorm_def]
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [WithLp.prod_norm_eq_sup]
    simp [abs_of_nonneg hc, hc]
  · have ht_pos : 0 < t.toReal :=
      ENNReal.toReal_pos (pos_of_gt (lt_of_lt_of_le zero_lt_one ht)).ne' ht_top
    rw [WithLp.prod_norm_eq_add ht_pos]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, abs_of_nonneg hc, abs_zero,
      Real.zero_rpow ht_pos.ne', add_zero, one_div, ← Real.rpow_mul hc,
      mul_inv_cancel₀ ht_pos.ne', Real.rpow_one]

/-- Evaluation of `pairLpNorm` on the second axis for $t \in [1, \infty]$ and $c \ge 0$. -/
theorem pairLpNorm_zero_snd {t : ℝ≥0∞} (ht : 1 ≤ t) {c : ℝ} (hc : 0 ≤ c) :
    pairLpNorm t 0 c = c := by
  rw [pairLpNorm_def]
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [WithLp.prod_norm_eq_sup]
    simp [abs_of_nonneg hc, hc]
  · have ht_pos : 0 < t.toReal :=
      ENNReal.toReal_pos (pos_of_gt (lt_of_lt_of_le zero_lt_one ht)).ne' ht_top
    rw [WithLp.prod_norm_eq_add ht_pos]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, abs_of_nonneg hc, abs_zero,
      Real.zero_rpow ht_pos.ne', zero_add, one_div, ← Real.rpow_mul hc,
      mul_inv_cancel₀ ht_pos.ne', Real.rpow_one]

/-- Homogeneity relation $\|(m, n)\|_t = x \mu_t(n a_2 / x)$ for any real solution
$m a_1 + n a_2 = x > 0$ (`paper.tex:L61, L112`). -/
theorem pairLpNorm_eq_mul_muAt {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {t : ℝ≥0∞} (ht : 1 ≤ t) {x m n : ℝ} (hx : 0 < x) (hmn : m * (a₁ : ℝ) + n * (a₂ : ℝ) = x) :
    pairLpNorm t m n = x * muAt a₁ a₂ t (n * (a₂ : ℝ) / x) := by
  have ha₁_ne : (a₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha₁.ne'
  have ha₂_ne : (a₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha₂.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  rw [muAt_eq_pairLpNorm, ← pairLpNorm_mul_of_nonneg ht hx.le]
  congr 1
  · have hm : m * (a₁ : ℝ) = x - n * (a₂ : ℝ) := by linarith
    calc
      m = (x - n * (a₂ : ℝ)) / (a₁ : ℝ) := by
        rw [← hm, mul_div_cancel_right₀ m ha₁_ne]
      _ = x * ((1 - n * (a₂ : ℝ) / x) / (a₁ : ℝ)) := by
        field_simp
  · field_simp

/-- Set equality $\{(x \mu_t(r)) : r \in [0, 1]\} =
\{\|(m, n)\|_t : m a_1 + n a_2 = x,\; m, n \ge 0\}$ for $x \ge 0$ (`paper.tex:L61`). -/
theorem image_Icc_mul_muAt_eq {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {t : ℝ≥0∞} (ht : 1 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    (fun r : ℝ ↦ x * muAt a₁ a₂ t r) '' Set.Icc 0 1 =
      {l : ℝ | ∃ m n : ℝ, 0 ≤ m ∧ 0 ≤ n ∧ m * (a₁ : ℝ) + n * (a₂ : ℝ) = x ∧
        l = pairLpNorm t m n} := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  ext l
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    refine ⟨x * (1 - r) / a₁, x * r / a₂, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg hx (by linarith)) ha₁_pos.le
    · exact div_nonneg (mul_nonneg hx hr0) ha₂_pos.le
    · field_simp
      ring
    · dsimp only
      rw [muAt_eq_pairLpNorm, ← pairLpNorm_mul_of_nonneg ht hx]
      congr 1
      · ring
      · ring
  · rintro ⟨m, n, hm0, hn0, hmn, rfl⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hm_zero : m = 0 := by nlinarith
      have hn_zero : n = 0 := by nlinarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      dsimp only
      rw [hm_zero, hn_zero, zero_mul, pairLpNorm_fst_zero ht le_rfl]
    · refine ⟨n * a₂ / x, ⟨?_, ?_⟩, (pairLpNorm_eq_mul_muAt ha₁ ha₂ ht hx_pos hmn).symm⟩
      · positivity
      · rw [div_le_one hx_pos]
        nlinarith

/-! ### 3. Upper Bound $\Delta_t(\langle a_1, a_2 \rangle) \subseteq [0, a_2]$ (`paper.tex:L45`) -/

private lemma abs_pairLpNorm_trade_le {a₁ a₂ : ℕ} (ha : a₁ < a₂) {t : ℝ≥0∞} (ht : 1 ≤ t)
    (m n' : ℕ) :
    |pairLpNorm t ((m + a₂ : ℕ) : ℝ) (n' : ℝ) -
      pairLpNorm t (m : ℝ) ((n' + a₁ : ℕ) : ℝ)| ≤ (a₂ : ℝ) := by
  have _ : Fact (1 ≤ t) := ⟨ht⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
  have ha₁0 : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
  have ha₂0 : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
  have h1 : pairLpNorm t ((m + a₂ : ℕ) : ℝ) (n' : ℝ) ≤
      pairLpNorm t (m : ℝ) ((n' + a₁ : ℕ) : ℝ) + (a₂ : ℝ) := by
    have hmono : pairLpNorm t ((m + a₂ : ℕ) : ℝ) (n' : ℝ) ≤
        pairLpNorm t ((m + a₂ : ℕ) : ℝ) ((n' + a₁ : ℕ) : ℝ) := by
      refine pairLpNorm_mono ht (by positivity) hn0 le_rfl ?_
      push_cast
      linarith
    have htri : pairLpNorm t ((m + a₂ : ℕ) : ℝ) ((n' + a₁ : ℕ) : ℝ) ≤
        pairLpNorm t (m : ℝ) ((n' + a₁ : ℕ) : ℝ) + pairLpNorm t (a₂ : ℝ) 0 := by
      rw [pairLpNorm_def, pairLpNorm_def, pairLpNorm_def]
      have hadd : WithLp.toLp t (((m + a₂ : ℕ) : ℝ), ((n' + a₁ : ℕ) : ℝ)) =
          WithLp.toLp t ((m : ℝ), ((n' + a₁ : ℕ) : ℝ)) +
            WithLp.toLp t ((a₂ : ℝ), (0 : ℝ)) := by
        apply WithLp.ofLp_injective t
        ext
        · simp [Nat.cast_add]
        · simp [Nat.cast_add]
      rw [hadd]
      exact norm_add_le _ _
    rw [pairLpNorm_fst_zero ht ha₂0] at htri
    exact hmono.trans htri
  have h2 : pairLpNorm t (m : ℝ) ((n' + a₁ : ℕ) : ℝ) ≤
      pairLpNorm t ((m + a₂ : ℕ) : ℝ) (n' : ℝ) + (a₂ : ℝ) := by
    have hmono : pairLpNorm t (m : ℝ) ((n' + a₁ : ℕ) : ℝ) ≤
        pairLpNorm t ((m + a₂ : ℕ) : ℝ) ((n' + a₁ : ℕ) : ℝ) := by
      refine pairLpNorm_mono ht hm0 (by positivity) ?_ le_rfl
      push_cast
      linarith
    have htri : pairLpNorm t ((m + a₂ : ℕ) : ℝ) ((n' + a₁ : ℕ) : ℝ) ≤
        pairLpNorm t ((m + a₂ : ℕ) : ℝ) (n' : ℝ) + pairLpNorm t 0 (a₁ : ℝ) := by
      rw [pairLpNorm_def, pairLpNorm_def, pairLpNorm_def]
      have hadd : WithLp.toLp t (((m + a₂ : ℕ) : ℝ), ((n' + a₁ : ℕ) : ℝ)) =
          WithLp.toLp t (((m + a₂ : ℕ) : ℝ), (n' : ℝ)) +
            WithLp.toLp t ((0 : ℝ), (a₁ : ℝ)) := by
        apply WithLp.ofLp_injective t
        ext
        · simp [Nat.cast_add]
        · simp [Nat.cast_add]
      rw [hadd]
      exact norm_add_le _ _
    rw [pairLpNorm_zero_snd ht ha₁0] at htri
    have ha_le : (a₁ : ℝ) ≤ (a₂ : ℝ) := Nat.cast_le.mpr ha.le
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma exists_crossing_step (K : ℕ) (f : ℕ → ℝ) {l₁ : ℝ}
    (h0 : f 0 ≤ l₁) (hK : l₁ < f K) :
    ∃ j < K, f j ≤ l₁ ∧ l₁ < f (j + 1) := by
  induction K with
  | zero => linarith
  | succ k ih =>
    by_cases hk : l₁ < f k
    · obtain ⟨j, hj, hle, hgt⟩ := ih hk
      exact ⟨j, Nat.lt_succ_of_lt hj, hle, hgt⟩
    · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hk, hK⟩

/-- Upper bound $\Delta_t(\langle a_1, a_2 \rangle) \subseteq [0, a_2]$ for all $t \in [1, \infty]$
(Cyrusian et al., Section 1, `paper.tex:L45`). -/
theorem tDeltaSet_twoGenSemigroup_subset_Icc {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ≥0∞} (ht : 1 ≤ t) :
    tDeltaSet t (twoGenSemigroup a₁ a₂) ⊆ Set.Icc 0 (a₂ : ℝ) := by
  rw [tDeltaSet_twoGenSemigroup_eq_pairDeltaSet ha₁ ha hcop t]
  rintro d hd
  simp only [pairDeltaSet, Set.mem_iUnion, pairDeltaSetAt, Set.mem_ofPred_eq] at hd
  rcases hd with ⟨x, _, l₁, ⟨⟨m₁, n₁⟩, hp₁, rfl⟩, l₂, ⟨⟨m₂, n₂⟩, hp₂, rfl⟩,
    hlt, hcons, rfl⟩
  rw [mem_pairFactorizations_iff] at hp₁ hp₂
  dsimp only at hp₁ hp₂ hlt hcons ⊢
  refine ⟨by linarith, ?_⟩
  have heq_int : (m₁ : ℤ) * a₁ + (n₁ : ℤ) * a₂ = (m₂ : ℤ) * a₁ + (n₂ : ℤ) * a₂ := by
    exact_mod_cast hp₁.trans hp₂.symm
  have hdvd_mul : (a₁ : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * (a₂ : ℤ) := by
    refine ⟨(m₂ : ℤ) - (m₁ : ℤ), ?_⟩
    linarith
  have hcop_int : IsCoprime (a₁ : ℤ) (a₂ : ℤ) := Nat.Coprime.isCoprime hcop
  have hdvd : (a₁ : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := hcop_int.dvd_of_dvd_mul_right hdvd_mul
  rcases hdvd with ⟨k, hk⟩
  have hm_eq : (m₂ : ℤ) - (m₁ : ℤ) = k * (a₂ : ℤ) := by
    have ha₁_ne : (a₁ : ℤ) ≠ 0 := by omega
    apply mul_right_cancel₀ ha₁_ne
    nlinarith
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · let K : ℕ := (-k).toNat
    have hK_eq : (K : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hKa₂ : K * a₂ + m₂ = m₁ := by
      zify
      rw [hK_eq]
      linarith
    have hKa₁ : n₁ + K * a₁ = n₂ := by
      zify
      rw [hK_eq]
      linarith
    let q : ℕ → ℕ × ℕ := fun j ↦ (m₁ - j * a₂, n₁ + j * a₁)
    have hq_mem : ∀ j ≤ K, q j ∈ pairFactorizations a₁ a₂ x := by
      intro j hj
      rw [mem_pairFactorizations_iff]
      dsimp [q]
      have hj_le : j * a₂ ≤ m₁ := by
        have hmul : j * a₂ ≤ K * a₂ := Nat.mul_le_mul_right a₂ hj
        omega
      zify [hj_le]
      linarith [hp₁]
    have hq0 : q 0 = (m₁, n₁) := by simp [q]
    have hqK : q K = (m₂, n₂) := by
      ext
      · dsimp [q]
        omega
      · dsimp [q]
        omega
    let f : ℕ → ℝ := fun j ↦ pairLpNorm t ((q j).1 : ℝ) ((q j).2 : ℝ)
    have hf0 : f 0 = pairLpNorm t (m₁ : ℝ) (n₁ : ℝ) := by simp [f, hq0]
    have hfK : f K = pairLpNorm t (m₂ : ℝ) (n₂ : ℝ) := by simp [f, hqK]
    obtain ⟨j, hjK, hfj_le, hfj1_gt⟩ :=
      exists_crossing_step K f (l₁ := pairLpNorm t (m₁ : ℝ) (n₁ : ℝ))
        hf0.le (hfK.symm ▸ hlt)
    have hfj1_mem : f (j + 1) ∈ pairLengthSet t a₁ a₂ x :=
      ⟨q (j + 1), hq_mem (j + 1) (by omega), rfl⟩
    have hfj1_ge : pairLpNorm t (m₂ : ℝ) (n₂ : ℝ) ≤ f (j + 1) := by
      rcases hcons (f (j + 1)) hfj1_mem with hle | hge
      · linarith
      · exact hge
    have hj_bound : (j + 1) * a₂ ≤ m₁ := by
      have hmul : (j + 1) * a₂ ≤ K * a₂ := Nat.mul_le_mul_right a₂ (by omega)
      omega
    have hstep := abs_pairLpNorm_trade_le ha ht (m₁ - (j + 1) * a₂) (n₁ + j * a₁)
    have hq_j : (q j).1 = m₁ - (j + 1) * a₂ + a₂ := by
      dsimp [q]
      have hsub : m₁ - (j + 1) * a₂ + a₂ = m₁ - j * a₂ := by
        have h1 : (j + 1) * a₂ = j * a₂ + a₂ := Nat.succ_mul j a₂
        omega
      exact hsub.symm
    have hq_j2 : (q j).2 = n₁ + j * a₁ := rfl
    have hq_j1_1 : (q (j + 1)).1 = m₁ - (j + 1) * a₂ := rfl
    have hq_j1_2 : (q (j + 1)).2 = n₁ + j * a₁ + a₁ := by
      dsimp [q]
      ring
    have habs : |f j - f (j + 1)| ≤ (a₂ : ℝ) := by
      dsimp [f]
      rw [hq_j, hq_j2, hq_j1_1, hq_j1_2]
      exact hstep
    have hdiff : f (j + 1) - f j ≤ (a₂ : ℝ) :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    linarith
  · have hm_same : m₁ = m₂ := by omega
    have hn_same : n₁ = n₂ := by omega
    subst hm_same hn_same
    linarith
  · let K : ℕ := k.toNat
    have hK_eq : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hKa₂ : m₁ + K * a₂ = m₂ := by
      zify
      rw [hK_eq]
      linarith
    have hKa₁ : K * a₁ + n₂ = n₁ := by
      zify
      rw [hK_eq]
      linarith
    let q : ℕ → ℕ × ℕ := fun j ↦ (m₁ + j * a₂, n₁ - j * a₁)
    have hq_mem : ∀ j ≤ K, q j ∈ pairFactorizations a₁ a₂ x := by
      intro j hj
      rw [mem_pairFactorizations_iff]
      dsimp [q]
      have hj_le : j * a₁ ≤ n₁ := by
        have hmul : j * a₁ ≤ K * a₁ := Nat.mul_le_mul_right a₁ hj
        omega
      zify [hj_le]
      linarith [hp₁]
    have hq0 : q 0 = (m₁, n₁) := by simp [q]
    have hqK : q K = (m₂, n₂) := by
      ext
      · dsimp [q]
        omega
      · dsimp [q]
        omega
    let f : ℕ → ℝ := fun j ↦ pairLpNorm t ((q j).1 : ℝ) ((q j).2 : ℝ)
    have hf0 : f 0 = pairLpNorm t (m₁ : ℝ) (n₁ : ℝ) := by simp [f, hq0]
    have hfK : f K = pairLpNorm t (m₂ : ℝ) (n₂ : ℝ) := by simp [f, hqK]
    obtain ⟨j, hjK, hfj_le, hfj1_gt⟩ :=
      exists_crossing_step K f (l₁ := pairLpNorm t (m₁ : ℝ) (n₁ : ℝ))
        hf0.le (hfK.symm ▸ hlt)
    have hfj1_mem : f (j + 1) ∈ pairLengthSet t a₁ a₂ x :=
      ⟨q (j + 1), hq_mem (j + 1) (by omega), rfl⟩
    have hfj1_ge : pairLpNorm t (m₂ : ℝ) (n₂ : ℝ) ≤ f (j + 1) := by
      rcases hcons (f (j + 1)) hfj1_mem with hle | hge
      · linarith
      · exact hge
    have hj_bound : (j + 1) * a₁ ≤ n₁ := by
      have hmul : (j + 1) * a₁ ≤ K * a₁ := Nat.mul_le_mul_right a₁ (by omega)
      omega
    have hstep := abs_pairLpNorm_trade_le ha ht (m₁ + j * a₂) (n₁ - (j + 1) * a₁)
    have hq_j1_1 : (q (j + 1)).1 = m₁ + j * a₂ + a₂ := by
      dsimp [q]
      ring
    have hq_j1_2 : (q (j + 1)).2 = n₁ - (j + 1) * a₁ := rfl
    have hq_j_1 : (q j).1 = m₁ + j * a₂ := rfl
    have hq_j_2 : (q j).2 = n₁ - (j + 1) * a₁ + a₁ := by
      dsimp [q]
      have hsub : n₁ - (j + 1) * a₁ + a₁ = n₁ - j * a₁ := by
        have h1 : (j + 1) * a₁ = j * a₁ + a₁ := Nat.succ_mul j a₁
        omega
      exact hsub.symm
    have habs : |f (j + 1) - f j| ≤ (a₂ : ℝ) := by
      dsimp [f]
      rw [hq_j1_1, hq_j1_2, hq_j_1, hq_j_2]
      exact hstep
    have hdiff : f (j + 1) - f j ≤ (a₂ : ℝ) := (le_abs_self _).trans habs
    linarith

/-- For coprime $1 < a_1 < a_2$ and $t > 1$, $t$ is dull iff the closure of $\Delta_t(S)$ equals
$[0, a_2]$ (`paper.tex:L45`). -/
theorem isDull_iff_closure_eq_Icc {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) :
    IsDull a₁ a₂ t ↔
      closure (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂)) = Set.Icc 0 (a₂ : ℝ) := by
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hsub : closure (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂)) ⊆
      Set.Icc 0 (a₂ : ℝ) :=
    closure_minimal (tDeltaSet_twoGenSemigroup_subset_Icc ha₁ ha hcop ht_enn) isClosed_Icc
  constructor
  · intro hd
    exact Set.Subset.antisymm hsub hd.2
  · intro heq
    exact ⟨ht, heq.symm.subset⟩

end Papers.arxiv_2404_02310
