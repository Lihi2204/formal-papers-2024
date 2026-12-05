module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.Prelims

/-!
# Basic Properties of `upperBF`, `lowerBF`, and `zeroBFLocus`

This module formalizes Section 3 of Yang and Huang, *A note on weak Banach mean equicontinuity*
(`arXiv:2401.09744v1`):

1. **Proposition 3.1**: Symmetry and triangle inequalities for the finite-window permutation
   matching sum/average (`permMatchSum_comm`, `orbitMatchAvg_comm`, `permMatchSum_triangle`,
   `orbitMatchAvg_triangle`) and for the weak Banach mean pseudometrics (`upperBF_comm`,
   `lowerBF_comm`, `upperBF_triangle`, `lowerBF_le_lowerBF_add_upperBF`).
2. **Proposition 3.2**: Orbit shift invariance of `upperBF`, `lowerBF`, and `bfDist`
   (`upperBF_iterate_self`, `upperBF_iterate_iterate`, `lowerBF_iterate_iterate`,
   `bfDist_iterate_iterate`) and invariance of the loci `zeroBFLocus`, `zeroLowerBFLocus`,
   `zeroBFFiber`, and `zeroLowerBFFiber`.
3. **Proposition 3.3**: Upper bound on `upperBF T x y` from lower bounds on the uniform visit
   frequencies of `x` and `y` into pairwise disjoint small-diameter subsets
   (`upperBF_le_of_disjoint_sets`).
4. **Proposition 3.4**: Analogous upper bound on `lowerBF T x y` along a sequence of windows
   `[m_r, n_r)` with `n_r - m_r → +∞` (`lowerBF_le_of_disjoint_sets_seq`).

## Main declarations

- `Papers.arxiv_2401_09744.permMatchSum_comm`, `Papers.arxiv_2401_09744.orbitMatchAvg_comm`,
  `Papers.arxiv_2401_09744.permMatchSum_triangle`,
  `Papers.arxiv_2401_09744.orbitMatchAvg_triangle`,
  `Papers.arxiv_2401_09744.upperBF_comm`, `Papers.arxiv_2401_09744.lowerBF_comm`,
  `Papers.arxiv_2401_09744.upperBF_triangle`,
  `Papers.arxiv_2401_09744.lowerBF_le_lowerBF_add_upperBF`.
- `Papers.arxiv_2401_09744.upperBF_iterate_self`,
  `Papers.arxiv_2401_09744.upperBF_iterate_iterate`,
  `Papers.arxiv_2401_09744.lowerBF_iterate_iterate`,
  `Papers.arxiv_2401_09744.bfDist_iterate_iterate`,
  `Papers.arxiv_2401_09744.mapsTo_zeroBFLocus_iterate`,
  `Papers.arxiv_2401_09744.mapsTo_zeroLowerBFLocus_iterate`,
  `Papers.arxiv_2401_09744.mapsTo_zeroBFFiber`,
  `Papers.arxiv_2401_09744.mapsTo_zeroLowerBFFiber`.
- `Papers.arxiv_2401_09744.upperBF_le_of_disjoint_sets`,
  `Papers.arxiv_2401_09744.lowerBF_le_of_disjoint_sets_seq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 3:
- Proposition 3.1 (`main.tex:292-368`): `permMatchSum_comm`, `orbitMatchAvg_comm`,
  `permMatchSum_triangle`, `orbitMatchAvg_triangle`, `upperBF_comm`, `lowerBF_comm`,
  `upperBF_triangle`, `lowerBF_le_lowerBF_add_upperBF`.
- Proposition 3.2 (`main.tex:376-440`): `upperBF_iterate_self`, `upperBF_iterate_iterate`,
  `lowerBF_iterate_iterate`, `bfDist_iterate_iterate`, `mapsTo_zeroBFLocus_iterate`,
  `mapsTo_zeroLowerBFLocus_iterate`, `mapsTo_zeroBFFiber`, `mapsTo_zeroLowerBFFiber`.
- Proposition 3.3 (`main.tex:444-531`): `upperBF_le_of_disjoint_sets`.
- Proposition 3.4 (`main.tex:534-551`): `lowerBF_le_of_disjoint_sets_seq`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2401_09744

variable {X : Type*} [PseudoMetricSpace X]

/-! ### 1. Proposition 3.1: Symmetry and triangle inequalities -/

section Proposition31

/-- **Proposition 3.1(1)**: Symmetry of the finite-window permutation matching sum. -/
theorem permMatchSum_comm (m n : ℕ) (x y : ℕ → X) :
    permMatchSum m n x y = permMatchSum m n y x := by
  have hle : ∀ u v : ℕ → X, permMatchSum m n u v ≤ permMatchSum m n v u := by
    intro u v
    obtain ⟨σ, hσ⟩ := exists_perm_eq_permMatchSum m n v u
    rw [← hσ]
    refine (permMatchSum_le m n u v σ.symm).trans_eq ?_
    refine Fintype.sum_equiv σ.symm _ _ fun k ↦ ?_
    simp [dist_comm]
  exact le_antisymm (hle x y) (hle y x)

/-- **Proposition 3.1(1) (normalized orbit form)**: Symmetry of `orbitMatchAvg`. -/
theorem orbitMatchAvg_comm (T : X → X) (m n : ℕ) (x y : X) :
    orbitMatchAvg T m n x y = orbitMatchAvg T m n y x := by
  simp only [orbitMatchAvg_def, permMatchAvg_def, permMatchSum_comm]

/-- **Proposition 3.1(2)**: Triangle inequality for the finite-window permutation matching sum. -/
theorem permMatchSum_triangle (m n : ℕ) (x y z : ℕ → X) :
    permMatchSum m n x z ≤ permMatchSum m n x y + permMatchSum m n y z := by
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_eq_permMatchSum m n x y
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_eq_permMatchSum m n y z
  rw [← hσ₁, ← hσ₂]
  refine (permMatchSum_le m n x z (σ₁.trans σ₂)).trans ?_
  calc
    ∑ k : Finset.Ico m n, dist (x k.1) (z ((σ₁.trans σ₂) k).1)
      ≤ ∑ k : Finset.Ico m n, (dist (x k.1) (y (σ₁ k).1) + dist (y (σ₁ k).1) (z (σ₂ (σ₁ k)).1)) :=
        Finset.sum_le_sum fun k _ ↦ dist_triangle _ _ _
    _ = ∑ k : Finset.Ico m n, dist (x k.1) (y (σ₁ k).1) +
        ∑ k : Finset.Ico m n, dist (y (σ₁ k).1) (z (σ₂ (σ₁ k)).1) :=
        Finset.sum_add_distrib
    _ = ∑ k : Finset.Ico m n, dist (x k.1) (y (σ₁ k).1) +
        ∑ k : Finset.Ico m n, dist (y k.1) (z (σ₂ k).1) := by
        congr 1
        exact Fintype.sum_equiv σ₁ _ _ fun _ ↦ rfl

/-- **Proposition 3.1(2) (normalized orbit form)**: Triangle inequality for `orbitMatchAvg`. -/
theorem orbitMatchAvg_triangle (T : X → X) (m n : ℕ) (x y z : X) :
    orbitMatchAvg T m n x z ≤ orbitMatchAvg T m n x y + orbitMatchAvg T m n y z := by
  simp only [orbitMatchAvg_def, permMatchAvg_def, ← add_div]
  exact div_le_div_of_nonneg_right (permMatchSum_triangle m n _ _ _) (Nat.cast_nonneg _)

/-- **Proposition 3.1(3) (upper)**: Symmetry $\overline{BF}(x, y) = \overline{BF}(y, x)$. -/
theorem upperBF_comm (T : X → X) (x y : X) :
    upperBF T x y = upperBF T y x := by
  simp only [upperBF_def, orbitMatchAvg_comm]

/-- **Proposition 3.1(3) (lower)**: Symmetry $\underline{BF}(x, y) = \underline{BF}(y, x)$. -/
theorem lowerBF_comm (T : X → X) (x y : X) :
    lowerBF T x y = lowerBF T y x := by
  simp only [lowerBF_def, orbitMatchAvg_comm]

/-- **Proposition 3.1(4) (upper)**: Triangle inequality
$\overline{BF}(x, z) \le \overline{BF}(x, y) + \overline{BF}(y, z)$. -/
theorem upperBF_triangle [CompactSpace X] (T : X → X) (x y z : X) :
    upperBF T x z ≤ upperBF T x y + upperBF T y z := by
  have hxy := isBoundedUnder_orbitMatchAvg T x y
  have hyz := isBoundedUnder_orbitMatchAvg T y z
  have hxz := isBoundedUnder_orbitMatchAvg T x z
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev1 : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter,
      orbitMatchAvg T p.1 p.2 x y < upperBF T x y + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperBF_def]; linarith) hxy.1
  have hev2 : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter,
      orbitMatchAvg T p.1 p.2 y z < upperBF T y z + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperBF_def]; linarith) hyz.1
  rw [upperBF_def]
  refine limsup_le_of_le hxz.2.2.1 ?_
  filter_upwards [hev1, hev2] with p h1 h2
  linarith [orbitMatchAvg_triangle T p.1 p.2 x y z]

/-- **Proposition 3.1(4) (mixed)**: Triangle inequality
$\underline{BF}(x, z) \le \underline{BF}(x, y) + \overline{BF}(y, z)$. -/
theorem lowerBF_le_lowerBF_add_upperBF [CompactSpace X] (T : X → X) (x y z : X) :
    lowerBF T x z ≤ lowerBF T x y + upperBF T y z := by
  have hxy := isBoundedUnder_orbitMatchAvg T x y
  have hyz := isBoundedUnder_orbitMatchAvg T y z
  have hxz := isBoundedUnder_orbitMatchAvg T x z
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_yz : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter,
      orbitMatchAvg T p.1 p.2 y z < upperBF T y z + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperBF_def]; linarith) hyz.1
  have hfreq_xy : ∃ᶠ p : ℕ × ℕ in banachIntervalFilter,
      orbitMatchAvg T p.1 p.2 x y < lowerBF T x y + ε / 2 :=
    frequently_lt_of_liminf_lt hxy.2.2.2 (by rw [← lowerBF_def]; linarith)
  rw [lowerBF_def]
  refine liminf_le_of_frequently_le ?_ hxz.2.1
  refine (hfreq_xy.and_eventually hev_yz).mono fun p ⟨h1, h2⟩ ↦ ?_
  linarith [orbitMatchAvg_triangle T p.1 p.2 x y z]

end Proposition31

/-! ### 2. Proposition 3.2: Orbit shift invariance -/

section Proposition32

/-- Orbit shift by `r` steps incurs at most `r` mismatched positions in any window `[m, n - 1]`,
so `upperBF T (T^[r] x) x = 0` on a compact space. -/
theorem upperBF_iterate_self [CompactSpace X] (T : X → X) (x : X) (r : ℕ) :
    upperBF T (T^[r] x) x = 0 := by
  classical
  refine le_antisymm ?_ (upperBF_nonneg T (T^[r] x) x)
  have hbd : ∀ p : ℕ × ℕ, p.1 + r < p.2 →
      orbitMatchAvg T p.1 p.2 (T^[r] x) x ≤
        (r : ℝ) * Metric.diam (Set.univ : Set X) / ((p.2 - p.1 : ℕ) : ℝ) := by
    intro ⟨m, n⟩ hmn
    let L : ℕ := n - m
    have hLpos : 0 < L := by omega
    have hLr : r < L := by omega
    let f : Finset.Ico m n → Finset.Ico m n := fun k ↦
      if hk : k.1 + r < n then
        ⟨k.1 + r, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp k.2).1; omega, hk⟩⟩
      else
        ⟨k.1 + r - L, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp k.2).1; omega,
          by have := (Finset.mem_Ico.mp k.2).2; omega⟩⟩
    have hf_inj : Injective f := by
      intro a b hab
      have ha := Finset.mem_Ico.mp a.2
      have hb := Finset.mem_Ico.mp b.2
      apply Subtype.ext
      have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      by_cases h1 : a.1 + r < n <;> by_cases h2 : b.1 + r < n
      · simp only [f, dite_eq_left h1, dite_eq_left h2] at hval; omega
      · simp only [f, dite_eq_left h1, dite_eq_right h2] at hval; omega
      · simp only [f, dite_eq_right h1, dite_eq_left h2] at hval; omega
      · simp only [f, dite_eq_right h1, dite_eq_right h2] at hval; omega
    let σ : Equiv.Perm (Finset.Ico m n) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    rw [orbitMatchAvg_def, permMatchAvg_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (permMatchSum_le m n _ _ σ).trans ?_
    let good : Finset (Finset.Ico m n) := Finset.univ.filter fun k ↦ k.1 + r < n
    let bad : Finset (Finset.Ico m n) := Finset.univ.filter fun k ↦ ¬ (k.1 + r < n)
    have hsplit : ∑ k : Finset.Ico m n, dist (T^[k.1] (T^[r] x)) (T^[(σ k).1] x) =
        ∑ k ∈ good, dist (T^[k.1] (T^[r] x)) (T^[(σ k).1] x) +
        ∑ k ∈ bad, dist (T^[k.1] (T^[r] x)) (T^[(σ k).1] x) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Finset.Ico m n ↦ k.1 + r < n) _).symm
    have hgood : ∑ k ∈ good, dist (T^[k.1] (T^[r] x)) (T^[(σ k).1] x) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' : k.1 + r < n := (Finset.mem_filter.mp hk).2
      have hσk : (σ k).1 = k.1 + r := by
        change (f k).1 = k.1 + r
        simp [f, hk']
      rw [hσk, ← Function.iterate_add_apply, dist_self]
    have hbad_card : bad.card ≤ r := by
      have hinj : ∀ k ∈ bad, k.1 ∈ Finset.Ico (n - r) n := by
        intro k hk
        have hk1 := Finset.mem_Ico.mp k.2
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨by omega, hk1.2⟩
      have hcard_le : bad.card ≤ (Finset.Ico (n - r) n).card := by
        refine Finset.card_le_card_of_injOn (fun k : Finset.Ico m n ↦ k.1) hinj ?_
        intro a _ b _ h
        exact Subtype.ext h
      simpa [Nat.card_Ico, show n - (n - r) = r by omega] using hcard_le
    rw [hsplit, hgood, zero_add]
    calc
      ∑ k ∈ bad, dist (T^[k.1] (T^[r] x)) (T^[(σ k).1] x)
        ≤ ∑ _k ∈ bad, Metric.diam (Set.univ : Set X) :=
          Finset.sum_le_sum fun _ _ ↦
            Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      _ = (bad.card : ℝ) * Metric.diam (Set.univ : Set X) := by simp
      _ ≤ (r : ℝ) * Metric.diam (Set.univ : Set X) := by
          gcongr
  have htend : Tendsto
      (fun p : ℕ × ℕ ↦ (r : ℝ) * Metric.diam (Set.univ : Set X) / ((p.2 - p.1 : ℕ) : ℝ))
      banachIntervalFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp tendsto_sub_banachIntervalFilter)
  have hev : ∀ᶠ p : ℕ × ℕ in banachIntervalFilter,
      orbitMatchAvg T p.1 p.2 (T^[r] x) x ≤
        (r : ℝ) * Metric.diam (Set.univ : Set X) / ((p.2 - p.1 : ℕ) : ℝ) := by
    rw [eventually_banachIntervalFilter]
    exact ⟨r + 1, fun m n hmn ↦ hbd (m, n) (by omega)⟩
  rw [upperBF_def]
  refine (limsup_le_limsup hev (isBoundedUnder_orbitMatchAvg T (T^[r] x) x).2.2.1
    htend.isBoundedUnder_le).trans_eq htend.limsup_eq

/-- **Proposition 3.2 (lower)**: $\underline{BF}(T^r x, T^s y) = \underline{BF}(x, y)$ for all
`r, s ∈ ℕ`. -/
theorem lowerBF_iterate_iterate [CompactSpace X] (T : X → X) (x y : X) (r s : ℕ) :
    lowerBF T (T^[r] x) (T^[s] y) = lowerBF T x y := by
  have hleft : ∀ u v : X, ∀ k : ℕ, lowerBF T (T^[k] u) v = lowerBF T u v := by
    intro u v k
    have h1 : lowerBF T (T^[k] u) v ≤ lowerBF T u v := by
      have h := lowerBF_le_lowerBF_add_upperBF T v u (T^[k] u)
      rw [lowerBF_comm T v (T^[k] u), lowerBF_comm T v u, upperBF_comm T u (T^[k] u),
        upperBF_iterate_self, add_zero] at h
      exact h
    have h2 : lowerBF T u v ≤ lowerBF T (T^[k] u) v := by
      have h := lowerBF_le_lowerBF_add_upperBF T v (T^[k] u) u
      rw [lowerBF_comm T v u, lowerBF_comm T v (T^[k] u), upperBF_iterate_self, add_zero] at h
      exact h
    exact le_antisymm h1 h2
  calc
    lowerBF T (T^[r] x) (T^[s] y) = lowerBF T (T^[s] y) (T^[r] x) := lowerBF_comm _ _ _
    _ = lowerBF T y (T^[r] x) := hleft y (T^[r] x) s
    _ = lowerBF T (T^[r] x) y := lowerBF_comm _ _ _
    _ = lowerBF T x y := hleft x y r

/-- **Proposition 3.2 (upper)**: $\overline{BF}(T^r x, T^s y) = \overline{BF}(x, y)$ for all
`r, s ∈ ℕ`. -/
theorem upperBF_iterate_iterate [CompactSpace X] (T : X → X) (x y : X) (r s : ℕ) :
    upperBF T (T^[r] x) (T^[s] y) = upperBF T x y := by
  have hleft : ∀ u v : X, ∀ k : ℕ, upperBF T (T^[k] u) v = upperBF T u v := by
    intro u v k
    have h1 : upperBF T (T^[k] u) v ≤ upperBF T u v := by
      have h := upperBF_triangle T (T^[k] u) u v
      rw [upperBF_iterate_self, zero_add] at h
      exact h
    have h2 : upperBF T u v ≤ upperBF T (T^[k] u) v := by
      have h := upperBF_triangle T u (T^[k] u) v
      rw [upperBF_comm T u (T^[k] u), upperBF_iterate_self, zero_add] at h
      exact h
    exact le_antisymm h1 h2
  calc
    upperBF T (T^[r] x) (T^[s] y) = upperBF T (T^[s] y) (T^[r] x) := upperBF_comm _ _ _
    _ = upperBF T y (T^[r] x) := hleft y (T^[r] x) s
    _ = upperBF T (T^[r] x) y := upperBF_comm _ _ _
    _ = upperBF T x y := hleft x y r

/-- **Proposition 3.2 (limit)**: If $BF(x, y)$ exists, then $BF(T^r x, T^s y)$ exists and equals
$BF(x, y)$. -/
theorem bfDist_iterate_iterate [CompactSpace X] (T : X → X) (x y : X) (r s : ℕ)
    (h : HasBF T x y) :
    HasBF T (T^[r] x) (T^[s] y) ∧ bfDist T (T^[r] x) (T^[s] y) = bfDist T x y := by
  refine ⟨?_, ?_⟩
  · rw [hasBF_iff] at h ⊢
    rw [upperBF_iterate_iterate, lowerBF_iterate_iterate]
    exact h
  · rw [bfDist_def, bfDist_def, upperBF_iterate_iterate]

/-- $N(BF)$ is invariant under $T^r \times T^s$ for all `r, s ∈ ℕ`. -/
theorem mapsTo_zeroBFLocus_iterate [CompactSpace X] (T : X → X) (r s : ℕ) :
    Set.MapsTo (Prod.map (T^[r]) (T^[s])) (zeroBFLocus T) (zeroBFLocus T) := by
  rintro ⟨x, y⟩ hp
  rw [mem_zeroBFLocus_iff] at hp ⊢
  have h := bfDist_iterate_iterate T x y r s hp.1
  exact ⟨h.1, h.2.trans hp.2⟩

/-- $N(\underline{BF})$ is invariant under $T^r \times T^s$ for all `r, s ∈ ℕ`. -/
theorem mapsTo_zeroLowerBFLocus_iterate [CompactSpace X] (T : X → X) (r s : ℕ) :
    Set.MapsTo (Prod.map (T^[r]) (T^[s])) (zeroLowerBFLocus T) (zeroLowerBFLocus T) := by
  rintro ⟨x, y⟩ h0
  rw [mem_zeroLowerBFLocus_iff] at h0 ⊢
  simpa [lowerBF_iterate_iterate] using h0

/-- The fiber $N(BF, x)$ is forward invariant under $T$. -/
theorem mapsTo_zeroBFFiber [CompactSpace X] (T : X → X) (x : X) :
    Set.MapsTo T (zeroBFFiber T x) (zeroBFFiber T x) := by
  intro y hy
  rw [mem_zeroBFFiber_iff] at hy ⊢
  have h := bfDist_iterate_iterate T x y 0 1 hy.1
  simpa using And.intro h.1 (h.2.trans hy.2)

/-- The fiber $N(\underline{BF}, x)$ is forward invariant under $T$. -/
theorem mapsTo_zeroLowerBFFiber [CompactSpace X] (T : X → X) (x : X) :
    Set.MapsTo T (zeroLowerBFFiber T x) (zeroLowerBFFiber T x) := by
  intro y h0
  rw [mem_zeroLowerBFFiber_iff] at h0 ⊢
  simpa using (lowerBF_iterate_iterate T x y 0 1).trans h0

end Proposition32

/-! ### 3. Propositions 3.3 and 3.4: Upper bounds via pairwise disjoint small-diameter sets -/

section Propositions33And34

/-- Finite-window matching upper bound: if `U_1, ..., U_{s₀}` are pairwise disjoint with
`diam(U_s) ≤ ε` and in window `[m, n - 1]` (`m < n`) both `x` and `y` visit each `U_s` at least
`r_s` times, then
`orbitMatchAvg T m n x y ≤ (ε * ∑ s, r_s + M * ((n - m) - ∑ s, r_s)) / (n - m)`. -/
lemma orbitMatchAvg_le_of_disjoint_counts [CompactSpace X] (T : X → X) {s₀ : ℕ}
    {U : Fin s₀ → Set X} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {ε : ℝ} (hdiam : ∀ s, Metric.diam (U s) ≤ ε)
    {m n : ℕ} (x y : X) (r : Fin s₀ → ℕ)
    (hrx : ∀ s, (r s : ℝ) ≤ ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] x))
    (hry : ∀ s, (r s : ℝ) ≤ ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] y)) :
    orbitMatchAvg T m n x y ≤
      (ε * (∑ s : Fin s₀, (r s : ℝ)) +
        Metric.diam (Set.univ : Set X) * (((n - m : ℕ) : ℝ) - ∑ s : Fin s₀, (r s : ℝ))) /
        ((n - m : ℕ) : ℝ) := by
  classical
  let Ix : Fin s₀ → Finset (Finset.Ico m n) :=
    fun s ↦ Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] x ∈ U s
  let Iy : Fin s₀ → Finset (Finset.Ico m n) :=
    fun s ↦ Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] y ∈ U s
  have hcard_ind : ∀ (z : X) (s : Fin s₀),
      ((Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U s).card : ℝ) =
        ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] z) := fun z s ↦ by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort (Finset.Ico m n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : T^[k.1] z ∈ U s <;> simp [Set.indicator, hk]
  have hIx_card : ∀ s, r s ≤ (Ix s).card := fun s ↦ by
    have h1 : (r s : ℝ) ≤ ((Ix s).card : ℝ) := (hrx s).trans_eq (hcard_ind x s).symm
    exact_mod_cast h1
  have hIy_card : ∀ s, r s ≤ (Iy s).card := fun s ↦ by
    have h1 : (r s : ℝ) ≤ ((Iy s).card : ℝ) := (hry s).trans_eq (hcard_ind y s).symm
    exact_mod_cast h1
  have hAx_ex : ∀ s, ∃ A ⊆ Ix s, A.card = r s := fun s ↦
    Finset.exists_subset_card_eq (hIx_card s)
  have hAy_ex : ∀ s, ∃ B ⊆ Iy s, B.card = r s := fun s ↦
    Finset.exists_subset_card_eq (hIy_card s)
  choose Ax hAx_sub hAx_card using hAx_ex
  choose Ay hAy_sub hAy_card using hAy_ex
  have hAx_disj : Pairwise fun i j ↦ Disjoint (Ax i) (Ax j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun k hki hkj ↦
      Set.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp (hAx_sub i hki)).2
        (Finset.mem_filter.mp (hAx_sub j hkj)).2
  have hAy_disj : Pairwise fun i j ↦ Disjoint (Ay i) (Ay j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun k hki hkj ↦
      Set.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp (hAy_sub i hki)).2
        (Finset.mem_filter.mp (hAy_sub j hkj)).2
  let A : Finset (Finset.Ico m n) := Finset.univ.biUnion Ax
  let B : Finset (Finset.Ico m n) := Finset.univ.biUnion Ay
  have hA_card : A.card = ∑ s : Fin s₀, r s := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hAx_disj hij)]
    exact Finset.sum_congr rfl fun s _ ↦ hAx_card s
  have hB_card : B.card = ∑ s : Fin s₀, r s := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hAy_disj hij)]
    exact Finset.sum_congr rfl fun s _ ↦ hAy_card s
  have hbij_s : ∀ s : Fin s₀, Nonempty ((Ax s) ≃ (Ay s)) := fun s ↦
    ⟨Fintype.equivOfCardEq (by simp [hAx_card s, hAy_card s])⟩
  let es : ∀ s : Fin s₀, (Ax s) ≃ (Ay s) := fun s ↦ Classical.choice (hbij_s s)
  have hcompl_card : (Finset.univ \ A).card = (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hA_card, hB_card]
  let eC : (Finset.univ \ A : Finset (Finset.Ico m n)) ≃
      (Finset.univ \ B : Finset (Finset.Ico m n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcompl_card)
  let σfun : Finset.Ico m n → Finset.Ico m n := fun k ↦
    if hk : k ∈ A then
      let s := (Finset.mem_biUnion.mp hk).choose
      have hs : k ∈ Ax s := (Finset.mem_biUnion.mp hk).choose_spec.2
      (es s ⟨k, hs⟩).1
    else
      (eC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1
  have hσ_mem_Ay : ∀ s (k : Finset.Ico m n) (hk : k ∈ Ax s), σfun k ∈ Ay s := by
    intro s k hk
    have hkA : k ∈ A := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hk⟩
    simp only [σfun, dite_eq_left hkA]
    set s' := (Finset.mem_biUnion.mp hkA).choose
    have hs' : k ∈ Ax s' := (Finset.mem_biUnion.mp hkA).choose_spec.2
    have hss' : s' = s := by
      by_contra hne
      exact Finset.disjoint_left.mp (hAx_disj hne) hs' hk
    subst hss'
    exact (es s' ⟨k, hs'⟩).2
  have hσ_inj : Injective σfun := by
    intro k₁ k₂ heq
    by_cases hk₁ : k₁ ∈ A <;> by_cases hk₂ : k₂ ∈ A
    · obtain ⟨s₁, _, hs₁⟩ := Finset.mem_biUnion.mp hk₁
      obtain ⟨s₂, _, hs₂⟩ := Finset.mem_biUnion.mp hk₂
      have hm₁ : σfun k₁ ∈ Ay s₁ := hσ_mem_Ay s₁ k₁ hs₁
      have hm₂ : σfun k₂ ∈ Ay s₂ := hσ_mem_Ay s₂ k₂ hs₂
      have hs12 : s₁ = s₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hAy_disj hne) hm₁ (heq ▸ hm₂)
      subst hs12
      simp only [σfun, dite_eq_left hk₁, dite_eq_left hk₂] at heq
      set t₁ := (Finset.mem_biUnion.mp hk₁).choose
      set t₂ := (Finset.mem_biUnion.mp hk₂).choose
      have ht₁ : k₁ ∈ Ax t₁ := (Finset.mem_biUnion.mp hk₁).choose_spec.2
      have ht₂ : k₂ ∈ Ax t₂ := (Finset.mem_biUnion.mp hk₂).choose_spec.2
      have heq1 : t₁ = s₁ := by
        by_contra hne; exact Finset.disjoint_left.mp (hAx_disj hne) ht₁ hs₁
      have heq2 : t₂ = s₁ := by
        by_contra hne; exact Finset.disjoint_left.mp (hAx_disj hne) ht₂ hs₂
      have heqt : t₁ = t₂ := heq1.trans heq2.symm
      have hcast : ∀ {u v : Fin s₀} (h : u = v) (hu : k₁ ∈ Ax u),
          (es v ⟨k₁, h ▸ hu⟩).1 = (es u ⟨k₁, hu⟩).1 := by
        rintro u _ rfl hu; rfl
      have hsub : (⟨k₁, heqt ▸ ht₁⟩ : Ax t₂) = ⟨k₂, ht₂⟩ := by
        apply (es t₂).injective
        apply Subtype.ext
        exact (hcast heqt ht₁).trans heq
      exact congrArg Subtype.val hsub
    · exfalso
      obtain ⟨s₁, _, hs₁⟩ := Finset.mem_biUnion.mp hk₁
      have hm₁ : σfun k₁ ∈ B :=
        Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ s₁, hσ_mem_Ay s₁ k₁ hs₁⟩
      have hm₂ : σfun k₂ ∈ Finset.univ \ B := by
        simp only [σfun, dite_eq_right hk₂]
        exact (eC ⟨k₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₂, hk₂⟩⟩).2
      exact (Finset.mem_sdiff.mp hm₂).2 (heq ▸ hm₁)
    · exfalso
      obtain ⟨s₂, _, hs₂⟩ := Finset.mem_biUnion.mp hk₂
      have hm₂ : σfun k₂ ∈ B :=
        Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ s₂, hσ_mem_Ay s₂ k₂ hs₂⟩
      have hm₁ : σfun k₁ ∈ Finset.univ \ B := by
        simp only [σfun, dite_eq_right hk₁]
        exact (eC ⟨k₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₁, hk₁⟩⟩).2
      exact (Finset.mem_sdiff.mp hm₁).2 (heq.symm ▸ hm₂)
    · simp only [σfun, dite_eq_right hk₁, dite_eq_right hk₂] at heq
      have hsub := eC.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  let σ : Equiv.Perm (Finset.Ico m n) :=
    Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  rw [orbitMatchAvg_def, permMatchAvg_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (permMatchSum_le m n _ _ σ).trans ?_
  have hsplit : ∑ k : Finset.Ico m n, dist (T^[k.1] x) (T^[(σ k).1] y) =
      ∑ k ∈ A, dist (T^[k.1] x) (T^[(σ k).1] y) +
      ∑ k ∈ Finset.univ \ A, dist (T^[k.1] x) (T^[(σ k).1] y) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
  rw [hsplit]
  have hA_le : ∑ k ∈ A, dist (T^[k.1] x) (T^[(σ k).1] y) ≤ ε * (A.card : ℝ) := by
    calc
      ∑ k ∈ A, dist (T^[k.1] x) (T^[(σ k).1] y)
        ≤ ∑ _k ∈ A, ε := Finset.sum_le_sum fun k hk ↦ by
          obtain ⟨s, _, hks⟩ := Finset.mem_biUnion.mp hk
          have hkx : T^[k.1] x ∈ U s := (Finset.mem_filter.mp (hAx_sub s hks)).2
          have hky : T^[(σ k).1] y ∈ U s :=
            (Finset.mem_filter.mp (hAy_sub s (hσ_mem_Ay s k hks))).2
          exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
            hkx hky).trans (hdiam s)
      _ = ε * (A.card : ℝ) := by simp [mul_comm]
  have hC_le : ∑ k ∈ Finset.univ \ A, dist (T^[k.1] x) (T^[(σ k).1] y) ≤
      Metric.diam (Set.univ : Set X) * ((Finset.univ \ A).card : ℝ) := by
    calc
      ∑ k ∈ Finset.univ \ A, dist (T^[k.1] x) (T^[(σ k).1] y)
        ≤ ∑ _k ∈ Finset.univ \ A, Metric.diam (Set.univ : Set X) :=
          Finset.sum_le_sum fun _ _ ↦
            Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      _ = Metric.diam (Set.univ : Set X) * ((Finset.univ \ A).card : ℝ) := by simp [mul_comm]
  have hA_le_nm : A.card ≤ n - m := by
    have h1 := Finset.card_le_univ A
    simpa [Fintype.card_coe, Nat.card_Ico] using h1
  have hC_card : ((Finset.univ \ A).card : ℝ) = ((n - m : ℕ) : ℝ) - (A.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    have hcard_univ : (Finset.univ : Finset (Finset.Ico m n)).card = n - m := by
      simp [Nat.card_Ico]
    rw [hcard_univ, Nat.cast_sub hA_le_nm]
  have hA_cast : (A.card : ℝ) = ∑ s : Fin s₀, (r s : ℝ) := by
    rw [hA_card, Nat.cast_sum]
  rw [hA_cast] at hA_le hC_card
  rw [hC_card] at hC_le
  exact add_le_add hA_le hC_le

/-- Per-window bound used by both Proposition 3.3 and Proposition 3.4: given a window `[m, n)` with
`m < n` where both `x` and `y` visit each `U s` with average frequency `> a s - δ`, we obtain an
explicit upper bound on `orbitMatchAvg T m n x y`. -/
private lemma orbitMatchAvg_le_of_freq_gt [CompactSpace X] (T : X → X) {s₀ : ℕ}
    {U : Fin s₀ → Set X} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {ε δ : ℝ} (hε : 0 < ε) (hdiam : ∀ s, Metric.diam (U s) ≤ ε)
    {m n : ℕ} (hmn : m < n) (x y : X) {a : Fin s₀ → ℝ} (ha_nonneg : ∀ s, 0 ≤ a s)
    (hδ : 0 < δ)
    (hfreq : ∀ s : Fin s₀,
      a s - δ < banachTimeAvg T ((U s).indicator 1) m n x ∧
      a s - δ < banachTimeAvg T ((U s).indicator 1) m n y) :
    orbitMatchAvg T m n x y ≤
      ε * (∑ s : Fin s₀, a s) + Metric.diam (Set.univ : Set X) * (1 - ∑ s : Fin s₀, a s) +
        (Metric.diam (Set.univ : Set X) * (s₀ : ℝ) * δ) +
        (ε * (s₀ : ℝ) / ((n - m : ℕ) : ℝ)) := by
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set L : ℕ := n - m
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let r : Fin s₀ → ℕ := fun s ↦ Nat.ceil ((a s - δ) * (L : ℝ))
  have hrx : ∀ s, (r s : ℝ) ≤ ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] x) := by
    intro s
    have hsum : ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] x) =
        banachTimeAvg T ((U s).indicator 1) m n x * (L : ℝ) := by
      rw [banachTimeAvg_def, div_mul_cancel₀ _ hLpos.ne']
    have hnat_sum :
        ∃ N : ℕ, (N : ℝ) = ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] x) := by
      classical
      refine ⟨((Finset.Ico m n).filter fun k ↦ T^[k] x ∈ U s).card, ?_⟩
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : T^[k] x ∈ U s <;> simp [Set.indicator, hk]
    obtain ⟨N, hN⟩ := hnat_sum
    rw [← hN]
    have hle : r s ≤ N := Nat.ceil_le.mpr (by
      rw [hN, hsum]; exact (mul_lt_mul_of_pos_right (hfreq s).1 hLpos).le)
    exact_mod_cast hle
  have hry : ∀ s, (r s : ℝ) ≤ ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] y) := by
    intro s
    have hsum : ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] y) =
        banachTimeAvg T ((U s).indicator 1) m n y * (L : ℝ) := by
      rw [banachTimeAvg_def, div_mul_cancel₀ _ hLpos.ne']
    have hnat_sum :
        ∃ N : ℕ, (N : ℝ) = ∑ k ∈ Finset.Ico m n, (U s).indicator (1 : X → ℝ) (T^[k] y) := by
      classical
      refine ⟨((Finset.Ico m n).filter fun k ↦ T^[k] y ∈ U s).card, ?_⟩
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : T^[k] y ∈ U s <;> simp [Set.indicator, hk]
    obtain ⟨N, hN⟩ := hnat_sum
    rw [← hN]
    have hle : r s ≤ N := Nat.ceil_le.mpr (by
      rw [hN, hsum]; exact (mul_lt_mul_of_pos_right (hfreq s).2 hLpos).le)
    exact_mod_cast hle
  have hr_lo : ∀ s, (a s - δ) * (L : ℝ) ≤ (r s : ℝ) := fun s ↦ Nat.le_ceil _
  have hr_hi : ∀ s, (r s : ℝ) ≤ a s * (L : ℝ) + 1 := fun s ↦ by
    by_cases hneg : (a s - δ) * (L : ℝ) ≤ 0
    · have hr0 : r s = 0 := Nat.ceil_eq_zero.mpr hneg
      rw [hr0, Nat.cast_zero]
      have : 0 ≤ a s * (L : ℝ) := mul_nonneg (ha_nonneg s) hLpos.le
      linarith
    · push Not at hneg
      have hlt := Nat.ceil_lt_add_one hneg.le
      have hsub : (a s - δ) * (L : ℝ) ≤ a s * (L : ℝ) := by nlinarith
      linarith
  have hstep := orbitMatchAvg_le_of_disjoint_counts T hdisj hdiam x y r hrx hry
  have hsum_hi : ∑ s : Fin s₀, (r s : ℝ) ≤ (∑ s : Fin s₀, a s) * (L : ℝ) + (s₀ : ℝ) := by
    calc
      ∑ s : Fin s₀, (r s : ℝ) ≤ ∑ s : Fin s₀, (a s * (L : ℝ) + 1) :=
        Finset.sum_le_sum fun s _ ↦ hr_hi s
      _ = (∑ s : Fin s₀, a s) * (L : ℝ) + (s₀ : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_lo : (∑ s : Fin s₀, a s) * (L : ℝ) - (s₀ : ℝ) * δ * (L : ℝ) ≤
      ∑ s : Fin s₀, (r s : ℝ) := by
    calc
      (∑ s : Fin s₀, a s) * (L : ℝ) - (s₀ : ℝ) * δ * (L : ℝ)
        = ∑ s : Fin s₀, (a s - δ) * (L : ℝ) := by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ s : Fin s₀, (r s : ℝ) := Finset.sum_le_sum fun s _ ↦ hr_lo s
  refine hstep.trans ?_
  have hnum : ε * (∑ s : Fin s₀, (r s : ℝ)) + M * ((L : ℝ) - ∑ s : Fin s₀, (r s : ℝ)) ≤
      (ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) + M * (s₀ : ℝ) * δ) * (L : ℝ) +
        ε * (s₀ : ℝ) := by
    have h1 : ε * (∑ s : Fin s₀, (r s : ℝ)) ≤
        ε * ((∑ s : Fin s₀, a s) * (L : ℝ) + (s₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_hi hε.le
    have h2 : M * ((L : ℝ) - ∑ s : Fin s₀, (r s : ℝ)) ≤
        M * ((L : ℝ) - ((∑ s : Fin s₀, a s) * (L : ℝ) - (s₀ : ℝ) * δ * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  rw [div_le_iff₀ hLpos]
  calc
    ε * (∑ s : Fin s₀, (r s : ℝ)) + M * ((L : ℝ) - ∑ s : Fin s₀, (r s : ℝ))
      ≤ (ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) + M * (s₀ : ℝ) * δ) * (L : ℝ) +
          ε * (s₀ : ℝ) := hnum
    _ = (ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) + M * (s₀ : ℝ) * δ +
          ε * (s₀ : ℝ) / (L : ℝ)) * (L : ℝ) := by
        field_simp [hLpos.ne']

/-- General filter form of Proposition 3.3: along any nontrivial filter `F : Filter (ℕ × ℕ)` with
`p.2 - p.1 → +∞`, lower bounds `a_s ≥ 0` on the liminf indicator averages of `x` and `y` yield an
upper bound on `limsup (fun p ↦ orbitMatchAvg T p.1 p.2 x y) F`. -/
theorem limsup_orbitMatchAvg_le_of_disjoint_sets [CompactSpace X]
    {F : Filter (ℕ × ℕ)} [NeBot F] (hF_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F atTop)
    (T : X → X) {s₀ : ℕ} {U : Fin s₀ → Set X} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {ε : ℝ} (hε : 0 < ε) (hdiam : ∀ s, Metric.diam (U s) ≤ ε)
    (x y : X) {a : Fin s₀ → ℝ} (ha_nonneg : ∀ s, 0 ≤ a s)
    (hax : ∀ s, a s ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 x) F)
    (hay : ∀ s, a s ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 y) F) :
    limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F ≤
      ε * (∑ s : Fin s₀, a s) + Metric.diam (Set.univ : Set X) * (1 - ∑ s : Fin s₀, a s) := by
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set δ : ℝ := η / ((M + ε + 1) * (s₀ + 1 : ℕ))
  have hδ : 0 < δ := by positivity
  have hev_s : ∀ s : Fin s₀, ∀ᶠ p : ℕ × ℕ in F,
      a s - δ < banachTimeAvg T ((U s).indicator 1) p.1 p.2 x ∧
      a s - δ < banachTimeAvg T ((U s).indicator 1) p.1 p.2 y := fun s ↦
    (eventually_lt_of_lt_liminf ((sub_lt_self (a s) hδ).trans_le (hax s))
      (isBoundedUnder_banachTimeAvg_indicator_filter F T (U s) x).2.1).and
      (eventually_lt_of_lt_liminf ((sub_lt_self (a s) hδ).trans_le (hay s))
        (isBoundedUnder_banachTimeAvg_indicator_filter F T (U s) y).2.1)
  have hF_lt : ∀ᶠ p : ℕ × ℕ in F, p.1 < p.2 := by
    filter_upwards [hF_len.eventually (eventually_ge_atTop 1)] with p hp
    omega
  have hev_all : ∀ᶠ p : ℕ × ℕ in F,
      p.1 < p.2 ∧ ∀ s : Fin s₀,
        a s - δ < banachTimeAvg T ((U s).indicator 1) p.1 p.2 x ∧
        a s - δ < banachTimeAvg T ((U s).indicator 1) p.1 p.2 y :=
    hF_lt.and (eventually_all.mpr hev_s)
  have hbound : ∀ᶠ p : ℕ × ℕ in F,
      orbitMatchAvg T p.1 p.2 x y ≤
        ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) +
          (M * s₀ * δ) + (ε * s₀ / ((p.2 - p.1 : ℕ) : ℝ)) := by
    filter_upwards [hev_all] with p ⟨hmn, hfreq⟩
    exact orbitMatchAvg_le_of_freq_gt T hdisj hε hdiam hmn x y ha_nonneg hδ hfreq
  have htend_rhs : Tendsto
      (fun p : ℕ × ℕ ↦ ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) +
        (M * s₀ * δ) + (ε * s₀ / ((p.2 - p.1 : ℕ) : ℝ)))
      F
      (𝓝 (ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) + (M * s₀ * δ) + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hF_len))
  have hlimsup : limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F ≤
      ε * (∑ s : Fin s₀, a s) + M * (1 - ∑ s : Fin s₀, a s) + (M * s₀ * δ) := by
    have hle := limsup_le_limsup hbound (isBoundedUnder_orbitMatchAvg_filter F T x y).2.2.1
      htend_rhs.isBoundedUnder_le
    simpa [htend_rhs.limsup_eq] using hle
  have hδ_bound : M * (s₀ : ℝ) * δ ≤ η := by
    have hdenom : 0 < (M + ε + 1) * ((s₀ + 1 : ℕ) : ℝ) := by positivity
    have hle_num : M * (s₀ : ℝ) ≤ (M + ε + 1) * ((s₀ + 1 : ℕ) : ℝ) := by
      have hs0 : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg _
      have hs1 : (s₀ : ℝ) ≤ ((s₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s₀
      nlinarith
    calc
      M * (s₀ : ℝ) * δ = (M * (s₀ : ℝ)) / ((M + ε + 1) * ((s₀ + 1 : ℕ) : ℝ)) * η := by
        simp only [δ]; ring
      _ ≤ 1 * η := by
        gcongr
        exact (div_le_one hdenom).mpr hle_num
      _ = η := one_mul η
  linarith

/-- **Proposition 3.3**: Let `(X, T)` be a topological dynamical system on a compact metric space
and `{U_s}_{s=1}^{s₀}` pairwise disjoint subsets with `diam(U_s) ≤ ε` (`ε > 0`). If for each `s`
there is `a_s ≥ 0` with
$\liminf_{n - m \to +\infty} \frac{1}{n - m} \sum_{k=m}^{n-1} \chi_{U_s}(T^k x) \ge a_s$ and
$\liminf_{n - m \to +\infty} \frac{1}{n - m} \sum_{k=m}^{n-1} \chi_{U_s}(T^k y) \ge a_s$, then
$\overline{BF}(x, y) \le \varepsilon \sum_s a_s + \mathrm{diam}(X) (1 - \sum_s a_s)$. -/
theorem upperBF_le_of_disjoint_sets [CompactSpace X] (T : X → X) {s₀ : ℕ}
    {U : Fin s₀ → Set X} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {ε : ℝ} (hε : 0 < ε) (hdiam : ∀ s, Metric.diam (U s) ≤ ε)
    (x y : X) {a : Fin s₀ → ℝ} (ha_nonneg : ∀ s, 0 ≤ a s)
    (hax : ∀ s, a s ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 x)
      banachIntervalFilter)
    (hay : ∀ s, a s ≤ liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 y)
      banachIntervalFilter) :
    upperBF T x y ≤
      ε * (∑ s : Fin s₀, a s) + Metric.diam (Set.univ : Set X) * (1 - ∑ s : Fin s₀, a s) := by
  rw [upperBF_def]
  exact limsup_orbitMatchAvg_le_of_disjoint_sets tendsto_sub_banachIntervalFilter T hdisj hε hdiam
    x y ha_nonneg hax hay

/-- **Proposition 3.4**: Let `(X, T)` be a topological dynamical system on a compact metric space
and `{U_s}_{s=1}^{s₀}` pairwise disjoint subsets with `diam(U_s) ≤ ε` (`ε > 0`). If there is a
sequence of windows `[m_r, n_r)` with `n_r - m_r → +∞` along which the visit frequencies of `x`
and `y` into each `U_s` have liminf at least `a_s ≥ 0`, then
$\underline{BF}(x, y) \le \varepsilon \sum_s a_s + \mathrm{diam}(X) (1 - \sum_s a_s)$. -/
theorem lowerBF_le_of_disjoint_sets_seq [CompactSpace X] (T : X → X) {s₀ : ℕ}
    {U : Fin s₀ → Set X} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {ε : ℝ} (hε : 0 < ε) (hdiam : ∀ s, Metric.diam (U s) ≤ ε)
    (x y : X) {m n : ℕ → ℕ} (hmn_top : Tendsto (fun r ↦ n r - m r) atTop atTop)
    {a : Fin s₀ → ℝ} (ha_nonneg : ∀ s, 0 ≤ a s)
    (hax : ∀ s, a s ≤ liminf (fun r ↦ banachTimeAvg T ((U s).indicator 1) (m r) (n r) x) atTop)
    (hay : ∀ s, a s ≤ liminf (fun r ↦ banachTimeAvg T ((U s).indicator 1) (m r) (n r) y) atTop) :
    lowerBF T x y ≤
      ε * (∑ s : Fin s₀, a s) + Metric.diam (Set.univ : Set X) * (1 - ∑ s : Fin s₀, a s) := by
  let F : Filter (ℕ × ℕ) := Filter.map (fun r ↦ (m r, n r)) atTop
  have hF_len : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) F atTop :=
    tendsto_map'_iff.mpr hmn_top
  have hseq_bd := isBoundedUnder_orbitMatchAvg_filter F T x y
  have hlo_le : lowerBF T x y ≤
      limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F := by
    rw [lowerBF_def]
    have h1 : liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter ≤
        liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) F :=
      liminf_le_liminf_of_le (tendsto_pair_banachIntervalFilter hmn_top)
        (isBoundedUnder_orbitMatchAvg T x y).2.1 hseq_bd.2.2.2
    exact h1.trans (liminf_le_limsup hseq_bd.1 hseq_bd.2.1)
  refine hlo_le.trans
    (limsup_orbitMatchAvg_le_of_disjoint_sets hF_len T hdisj hε hdiam x y ha_nonneg ?_ ?_)
  · intro s
    have heq : liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 x) F =
        liminf (fun r ↦ banachTimeAvg T ((U s).indicator 1) (m r) (n r) x) atTop := by
      simp only [F, Filter.liminf_eq, Filter.eventually_map]
    rw [heq]
    exact hax s
  · intro s
    have heq : liminf (fun p : ℕ × ℕ ↦ banachTimeAvg T ((U s).indicator 1) p.1 p.2 y) F =
        liminf (fun r ↦ banachTimeAvg T ((U s).indicator 1) (m r) (n r) y) atTop := by
      simp only [F, Filter.liminf_eq, Filter.eventually_map]
    rw [heq]
    exact hay s
end Propositions33And34

end Papers.arxiv_2401_09744
