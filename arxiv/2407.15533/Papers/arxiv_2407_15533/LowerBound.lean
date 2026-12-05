module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Repulsion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Sort

/-!
# Tree Cauchy–Schwarz Lower Bounds and Tail Concentration

Formalization of Section 3.2 (`\label{ss.lbspr}`, lines 1049–1220) and the tail-concentration
bound in Theorem `\label{main.3}(iii)` / Section 4 (`\label{ss.bdspreading}`, lines 432–438
and 1307–1450) of `explosion-arxiv.tex` (`arXiv:2407.15533`).

## Main declarations

* `Papers.arxiv_2407_15533.sq_mean_subset_le_mul_spreadCost`,
  `Papers.arxiv_2407_15533.spreadCost_ge_of_subset_lower`,
  `Papers.arxiv_2407_15533.spreadCost_ge_of_subset_upper`: tree-ancestor Cauchy–Schwarz
  inequality bounding the squared mean displacement of any nonempty subset
  $P \subseteq \mathbb{T}^{(N)}$ from the root by
  $(2^{N+1} / |P|) \, S_{\mathrm{spr}}(h, \mathbb{T}^{(N)})$.
* `Papers.arxiv_2407_15533.realMedian`,
  `Papers.arxiv_2407_15533.card_binGen_filter_realMedian_le`,
  `Papers.arxiv_2407_15533.card_binGen_filter_le_realMedian`: order-statistic median of a
  configuration on $\mathbb{T}^{(N)}$ with two-sided half-population cardinality guarantees.
* `Papers.arxiv_2407_15533.totalCost_ge_bucket_or_spread`,
  `Papers.arxiv_2407_15533.totalCost_ge_const_mul`,
  `Papers.arxiv_2407_15533.totalCost_ge_of_fixed_params`: non-asymptotic and large-$N$ lower
  bounds on $S(h, \mathbb{T}^{(N)})$ of order $(\beta\varepsilon)^{2/3} 2^{4N/3}$ without
  symmetry assumptions.
* `Papers.arxiv_2407_15533.card_abs_gt_le_of_spreadCost_le`: tail-concentration bound showing
  that any rooted configuration with
  $S_{\mathrm{spr}}(h, \mathbb{T}^{(N)}) \le C (\beta\varepsilon)^{2/3} 2^{4N/3}$ has at most
  $\delta 2^N$ particles outside $[-R, R]$ for
  $R = (2\sqrt{C} + 1) 2^{2N/3} (\beta\varepsilon)^{1/3} / \delta$.

## Source correspondence

* `\label{lowerbound.1}` (Section 3.2): `sq_mean_subset_le_mul_spreadCost`,
  `totalCost_ge_bucket_or_spread`, `totalCost_ge_const_mul`, `totalCost_ge_of_fixed_params`.
* `\label{main.3}(iii)` (Section 1.3 and Section 4): `card_abs_gt_le_of_spreadCost_le`.

## Formalization Notes

In `\label{lowerbound.1}` (`\label{lowerbound.20}`, lines 1052–1061), the source states
leading constant $\frac{2}{3} 2^{2/3} \approx 1.0583$, which is false for all sufficiently large
$N$ (`freezeConfig (linearBoundary M ε) M` achieves leading cost at most
$\frac{593}{576}(\beta\varepsilon)^{2/3} 2^{4N/3} < \frac{25}{24}(\beta\varepsilon)^{2/3}
2^{4N/3}$, formalized in `erratum_lowerbound_20_counterexample`). The proof in Section 3.2
restricts to symmetric profiles ($n_{-\ell-1} = n_\ell$), replaces discrete sums and
$(2^{N-1}-1)^2$ by continuous integrals, and omits the parameter-window condition
$2^{-2N} \le \beta/\varepsilon^2 \le 2^{N-9}$ needed for $1 \le K \le 2^{N-3}$. In Theorem
`\label{main.3}(iii)` (line 435), the threshold formula includes a stray unbound symbol $\gamma$
($c'' 2^{2N/3}(\beta\varepsilon)^{1/3}\gamma/\delta$), and the proof in Section 4 again restricts
to symmetric continuous profiles. We prove general non-asymptotic bounds for arbitrary
configurations (`totalCost_ge_bucket_or_spread`, `totalCost_ge_const_mul` with explicit constant
$1/128$, and `card_abs_gt_le_of_spreadCost_le` for $\delta > 0$ with $c'' = 2\sqrt{C} + 1$,
omitting the stray $\gamma$).
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Tree-ancestor Cauchy–Schwarz displacement inequality -/

private lemma sub_root_eq_sum_take_incr (h : List Bool → ℝ) :
    ∀ {N : ℕ} {z : List Bool}, z ∈ binGen N →
      h z - h [] = ∑ k ∈ Finset.Icc 1 N, (h (z.take k) - h (z.take (k - 1)))
  | 0, z, hz => by
    rw [binGen_zero] at hz
    have hnil : z = [] := Finset.mem_singleton.mp hz
    subst hnil
    simp
  | N + 1, z, hz => by
    rw [binGen_succ, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map] at hz
    simp only [appendBoolEmb_apply] at hz
    have hstep : ∀ (w : List Bool) (b : Bool), w ∈ binGen N →
        h (w ++ [b]) - h [] =
          ∑ k ∈ Finset.Icc 1 (N + 1), (h ((w ++ [b]).take k) - h ((w ++ [b]).take (k - 1))) := by
      intro w b hw
      have hlen : w.length = N := mem_binGen_iff.mp hw
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have htop : (w ++ [b]).take (N + 1) = w ++ [b] :=
        List.take_of_length_le (by simp [hlen])
      have hprev : (w ++ [b]).take N = w := by
        rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
      have hcongr : ∑ k ∈ Finset.Icc 1 N,
            (h ((w ++ [b]).take k) - h ((w ++ [b]).take (k - 1))) =
          ∑ k ∈ Finset.Icc 1 N, (h (w.take k) - h (w.take (k - 1))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      rw [htop, Nat.add_sub_cancel, hprev, hcongr, ← sub_root_eq_sum_take_incr h hw]
      ring
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact hstep w false hw
    · exact hstep w true hw

private lemma dropLast_take_eq {z : List Bool} {k N : ℕ} (hz : z ∈ binGen N)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (z.take k).dropLast = z.take (k - 1) := by
  have hlen : z.length = N := mem_binGen_iff.mp hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, List.take_add_one]
  have hget : z[m]? = some z[m] := List.getElem?_eq_getElem (by omega)
  rw [hget, Option.toList_some, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
    List.append_nil]

private lemma sum_subset_sub_root_eq (h : List Bool → ℝ) {N : ℕ} {P : Finset (List Bool)}
    (hP : P ⊆ binGen N) :
    ∑ z ∈ P, (h z - h []) =
      ∑ k ∈ Finset.Icc 1 N, ∑ w ∈ binGen k,
        ((P.filter (fun z ↦ z.take k = w)).card : ℝ) * (h w - h w.dropLast) := by
  have h1 : ∑ z ∈ P, (h z - h []) =
      ∑ k ∈ Finset.Icc 1 N, ∑ z ∈ P, (h (z.take k) - h (z.take (k - 1))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z hz ↦ sub_root_eq_sum_take_incr h (hP hz)
  rw [h1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hmaps : (P : Set (List Bool)).MapsTo (fun z ↦ z.take k) (binGen k) :=
    fun z hz ↦ take_mem_binGen (hP hz) hkN
  have hfib := Finset.sum_fiberwise_of_maps_to (fun z hz ↦ hmaps hz)
    (fun z ↦ h (z.take k) - h (z.take (k - 1)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hterm : ∀ z ∈ P.filter (fun z ↦ z.take k = w),
      h (z.take k) - h (z.take (k - 1)) = h w - h w.dropLast := by
    intro z hz
    obtain ⟨hzP, rfl⟩ := Finset.mem_filter.mp hz
    rw [dropLast_take_eq (hP hzP) hk1 hkN]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma card_filter_take_le {N : ℕ} (k : ℕ) {P : Finset (List Bool)} (hP : P ⊆ binGen N)
    (w : List Bool) :
    (P.filter (fun z ↦ z.take k = w)).card ≤ 2 ^ (N - k) := by
  let Q : Finset (List Bool) := P.filter (fun z ↦ z.take k = w)
  have himg : Q.image (fun z ↦ z.drop k) ⊆ binGen (N - k) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    have hzN : z.length = N := mem_binGen_iff.mp (hP (Finset.mem_filter.mp hz).1)
    rw [mem_binGen_iff, List.length_drop, hzN]
  have hinj : Set.InjOn (fun z : List Bool ↦ z.drop k) (Q : Set (List Bool)) := by
    intro z₁ hz₁ z₂ hz₂ hdrop
    dsimp only at hdrop
    have ht₁ : z₁.take k = w := (Finset.mem_filter.mp hz₁).2
    have ht₂ : z₂.take k = w := (Finset.mem_filter.mp hz₂).2
    rw [← List.take_append_drop k z₁, ← List.take_append_drop k z₂, ht₁, ht₂, hdrop]
  calc Q.card = (Q.image (fun z ↦ z.drop k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (binGen (N - k)).card := Finset.card_le_card himg
    _ = 2 ^ (N - k) := card_binGen (N - k)

private lemma sum_Icc_two_pow_sub_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N - k) ≤ (2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    have hshift : ∑ k ∈ Finset.Icc 2 (N + 1), (2 : ℝ) ^ (N + 1 - k) =
        ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N - k) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        congr 1
        omega
    rw [hshift, pow_succ']
    linarith

private lemma sum_filter_take_sq_le {N : ℕ} {P : Finset (List Bool)} (hP : P ⊆ binGen N) :
    ∑ k ∈ Finset.Icc 1 N, ∑ w ∈ binGen k,
        ((P.filter (fun z ↦ z.take k = w)).card : ℝ) ^ 2 ≤
      (2 : ℝ) ^ N * (P.card : ℝ) := by
  have hk_bound : ∀ k ∈ Finset.Icc 1 N,
      ∑ w ∈ binGen k, ((P.filter (fun z ↦ z.take k = w)).card : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (N - k) * (P.card : ℝ) := by
    intro k hk
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hmaps : (P : Set (List Bool)).MapsTo (fun z ↦ z.take k) (binGen k) :=
      fun z hz ↦ take_mem_binGen (hP hz) hkN
    have hcard_sum :
        ∑ w ∈ binGen k, ((P.filter (fun z ↦ z.take k = w)).card : ℝ) = (P.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
    calc ∑ w ∈ binGen k, ((P.filter (fun z ↦ z.take k = w)).card : ℝ) ^ 2
        ≤ ∑ w ∈ binGen k, (2 : ℝ) ^ (N - k) * ((P.filter (fun z ↦ z.take k = w)).card : ℝ) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hle : ((P.filter (fun z ↦ z.take k = w)).card : ℝ) ≤ (2 : ℝ) ^ (N - k) := by
            exact_mod_cast card_filter_take_le k hP w
          rw [sq]
          exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (N - k) * ∑ w ∈ binGen k, ((P.filter (fun z ↦ z.take k = w)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (N - k) * (P.card : ℝ) := by rw [hcard_sum]
  calc ∑ k ∈ Finset.Icc 1 N, ∑ w ∈ binGen k,
          ((P.filter (fun z ↦ z.take k = w)).card : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N - k) * (P.card : ℝ) := Finset.sum_le_sum hk_bound
    _ = (∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N - k)) * (P.card : ℝ) := by rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ N * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_Icc_two_pow_sub_le N) (Nat.cast_nonneg _)

private lemma sum_sq_le_two_pow_succ_div_mul (N : ℕ) {c S disp : ℝ} (hc : 0 < c)
    (hsq : disp ^ 2 ≤ ((2 : ℝ) ^ N * c) * (2 * S)) :
    (disp / c) ^ 2 ≤ (2 : ℝ) ^ (N + 1) / c * S := by
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hc)]
  have hrew : ((2 : ℝ) ^ N * c) * (2 * S) = (2 : ℝ) ^ (N + 1) / c * S * c ^ 2 := by
    rw [pow_succ]
    field_simp [hc.ne']
  linarith

/-- Tree-ancestor Cauchy–Schwarz displacement inequality: for any configuration `h`, horizon `N`,
and nonempty subset `P ⊆ binGen N`, the squared average displacement of `P` from the root is at
most `(2 ^ (N + 1) / P.card) * spreadCost h N`. -/
theorem sq_mean_subset_le_mul_spreadCost (h : List Bool → ℝ) {N : ℕ} {P : Finset (List Bool)}
    (hP : P ⊆ binGen N) (hPne : P.Nonempty) :
    ((∑ z ∈ P, (h z - h [])) / (P.card : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ (N + 1) / (P.card : ℝ) * spreadCost h N := by
  let S := (Finset.Icc 1 N).sigma (fun k ↦ binGen k)
  let a : (Σ _ : ℕ, List Bool) → ℝ := fun p ↦ ((P.filter (fun z ↦ z.take p.1 = p.2)).card : ℝ)
  let b : (Σ _ : ℕ, List Bool) → ℝ := fun p ↦ h p.2 - h p.2.dropLast
  have hsum_eq : ∑ z ∈ P, (h z - h []) = ∑ p ∈ S, a p * b p := by
    rw [sum_subset_sub_root_eq h hP, Finset.sum_sigma]
  have ha_sq : ∑ p ∈ S, a p ^ 2 ≤ (2 : ℝ) ^ N * (P.card : ℝ) := by
    rw [Finset.sum_sigma]
    exact sum_filter_take_sq_le hP
  have hb_sq : ∑ p ∈ S, b p ^ 2 = 2 * spreadCost h N := by
    rw [Finset.sum_sigma, spreadCost_eq_half_sum_incr]
    ring
  have hcs : (∑ z ∈ P, (h z - h [])) ^ 2 ≤
      ((2 : ℝ) ^ N * (P.card : ℝ)) * (2 * spreadCost h N) := by
    rw [hsum_eq]
    calc (∑ p ∈ S, a p * b p) ^ 2
        ≤ (∑ p ∈ S, a p ^ 2) * (∑ p ∈ S, b p ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq S a b
      _ ≤ ((2 : ℝ) ^ N * (P.card : ℝ)) * (2 * spreadCost h N) := by
          rw [hb_sq]
          exact mul_le_mul_of_nonneg_right ha_sq (by linarith [spreadCost_nonneg h N])
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hPne)
  exact sum_sq_le_two_pow_succ_div_mul N hcard_pos hcs

/-- Lower bound on `spreadCost h N` when a nonempty subset `P ⊆ binGen N` lies at displacement at
least `R ≥ 0` above the root `h []`. -/
theorem spreadCost_ge_of_subset_lower (h : List Bool → ℝ) {N : ℕ} {P : Finset (List Bool)}
    (hP : P ⊆ binGen N) (hPne : P.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hlow : ∀ z ∈ P, R ≤ h z - h []) :
    R ^ 2 * (P.card : ℝ) ≤ (2 : ℝ) ^ (N + 1) * spreadCost h N := by
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hPne)
  have hsum : R * (P.card : ℝ) ≤ ∑ z ∈ P, (h z - h []) := by
    calc R * (P.card : ℝ) = ∑ _z ∈ P, R := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ P, (h z - h []) := Finset.sum_le_sum hlow
  have hmean : R ≤ (∑ z ∈ P, (h z - h [])) / (P.card : ℝ) := (le_div_iff₀ hcard_pos).mpr hsum
  have hsq : R ^ 2 ≤ ((∑ z ∈ P, (h z - h [])) / (P.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hR hmean 2
  have hcs := hsq.trans (sq_mean_subset_le_mul_spreadCost h hP hPne)
  calc R ^ 2 * (P.card : ℝ)
      ≤ ((2 : ℝ) ^ (N + 1) / (P.card : ℝ) * spreadCost h N) * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_right hcs hcard_pos.le
    _ = (2 : ℝ) ^ (N + 1) * spreadCost h N := by field_simp [hcard_pos.ne']

/-- Lower bound on `spreadCost h N` when a nonempty subset `P ⊆ binGen N` lies at displacement at
least `R ≥ 0` below the root `h []`. -/
theorem spreadCost_ge_of_subset_upper (h : List Bool → ℝ) {N : ℕ} {P : Finset (List Bool)}
    (hP : P ⊆ binGen N) (hPne : P.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hup : ∀ z ∈ P, R ≤ h [] - h z) :
    R ^ 2 * (P.card : ℝ) ≤ (2 : ℝ) ^ (N + 1) * spreadCost h N := by
  have hneg : spreadCost (fun z ↦ -h z) N = spreadCost h N := by
    simp only [spreadCost_def, genSpreadCost_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    ring
  have hlow : ∀ z ∈ P, R ≤ (-h z) - (-h []) := fun z hz ↦ by linarith [hup z hz]
  simpa only [hneg] using spreadCost_ge_of_subset_lower (fun z ↦ -h z) hP hPne hR hlow

/-! ### Order-statistic median on generation $N$ -/

/-- Upper-middle order statistic of `h` on `binGen N`, defined as entry `2 ^ N / 2` of the
nondecreasingly sorted multiset of generation-`N` positions. -/
noncomputable def realMedian (N : ℕ) (h : List Bool → ℝ) : ℝ :=
  (((binGen N).val.map h).sort (· ≤ ·))[2 ^ N / 2]!

/-- Unfolding identity for `realMedian`. -/
theorem realMedian_def (N : ℕ) (h : List Bool → ℝ) :
    realMedian N h = (((binGen N).val.map h).sort (· ≤ ·))[2 ^ N / 2]! := by rfl

private lemma countP_eq_card_filter_range {α : Type*} [Inhabited α] (L : List α) (p : α → Bool) :
    L.countP p = ((Finset.range L.length).filter (fun i ↦ p L[i]!)).card := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have hrange : Finset.range (xs.length + 1) =
        insert 0 ((Finset.range xs.length).image Nat.succ) := by
      ext j
      cases j with
      | zero => simp
      | succ k => simp
    simp only [List.length_cons, List.countP_cons, ih]
    rw [hrange, Finset.filter_insert]
    have h0 : (a :: xs)[0]! = a := rfl
    rw [h0]
    have hbij : ((Finset.range xs.length).image Nat.succ).filter (fun i ↦ p (a :: xs)[i]!) =
        ((Finset.range xs.length).filter (fun i ↦ p xs[i]!)).image Nat.succ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hp⟩
        exact ⟨i, ⟨hi, by simpa using hp⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, by simpa using hp⟩
    have hnotmem : (0 : ℕ) ∉
        ((Finset.range xs.length).filter (fun i ↦ p xs[i]!)).image Nat.succ := by simp
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, hbij, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ Nat.succ_injective]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, hbij,
        Finset.card_image_of_injective _ Nat.succ_injective]
      omega

private lemma countP_binGen_eq_countP_sort (N : ℕ) (h : List Bool → ℝ) (p : ℝ → Bool) :
    ((binGen N).filter (fun z ↦ p (h z))).card =
      (((binGen N).val.map h).sort (· ≤ ·)).countP p := by
  have hdec : (((binGen N).val.map h).sort (· ≤ ·)).countP p =
      Multiset.countP (fun x ↦ p x = true)
        ((((binGen N).val.map h).sort (· ≤ ·) : Multiset ℝ)) := by
    rw [Multiset.coe_countP]
    rfl
  rw [hdec, Multiset.sort_eq, Multiset.countP_eq_card_filter, Multiset.filter_map,
    Multiset.card_map]
  rfl

/-- At least `2 ^ (N - 1)` generation-`N` particles lie at or above `realMedian N h`. -/
theorem card_binGen_filter_realMedian_le (N : ℕ) (h : List Bool → ℝ) :
    2 ^ (N - 1) ≤ ((binGen N).filter (fun z ↦ realMedian N h ≤ h z)).card := by
  let L := ((binGen N).val.map h).sort (· ≤ ·)
  have hlen : L.length = 2 ^ N := by
    rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def, card_binGen]
  have hsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hidx_lt : 2 ^ N / 2 < L.length := by
    rw [hlen]
    exact Nat.div_lt_self (by positivity) (by omega)
  have hmed_eq : realMedian N h = L[2 ^ N / 2] := by
    rw [realMedian_def]
    exact getElem!_pos L (2 ^ N / 2) hidx_lt
  have hcount : ((binGen N).filter (fun z ↦ realMedian N h ≤ h z)).card =
      L.countP (fun x ↦ decide (realMedian N h ≤ x)) := by
    simpa using countP_binGen_eq_countP_sort N h (fun x ↦ decide (realMedian N h ≤ x))
  rw [hcount, countP_eq_card_filter_range]
  have hsub : (Finset.Ico (2 ^ N / 2) L.length).card ≤
      ((Finset.range L.length).filter (fun i ↦ decide (realMedian N h ≤ L[i]!))).card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hhi, decide_eq_true ?_⟩
    rw [hmed_eq, getElem!_pos L i hhi]
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted _ _ hidx_lt hhi hlt
  rw [Nat.card_Ico] at hsub
  have hhalf : 2 ^ (N - 1) ≤ L.length - 2 ^ N / 2 := by
    rw [hlen]
    cases N with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ', Nat.mul_div_cancel_left _ (by omega)]
      omega
  exact hhalf.trans hsub

/-- At least `2 ^ (N - 1)` generation-`N` particles lie at or below `realMedian N h`. -/
theorem card_binGen_filter_le_realMedian (N : ℕ) (h : List Bool → ℝ) :
    2 ^ (N - 1) ≤ ((binGen N).filter (fun z ↦ h z ≤ realMedian N h)).card := by
  let L := ((binGen N).val.map h).sort (· ≤ ·)
  have hlen : L.length = 2 ^ N := by
    rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def, card_binGen]
  have hsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hidx_lt : 2 ^ N / 2 < L.length := by
    rw [hlen]
    exact Nat.div_lt_self (by positivity) (by omega)
  have hmed_eq : realMedian N h = L[2 ^ N / 2] := by
    rw [realMedian_def]
    exact getElem!_pos L (2 ^ N / 2) hidx_lt
  have hcount : ((binGen N).filter (fun z ↦ h z ≤ realMedian N h)).card =
      L.countP (fun x ↦ decide (x ≤ realMedian N h)) := by
    simpa using countP_binGen_eq_countP_sort N h (fun x ↦ decide (x ≤ realMedian N h))
  rw [hcount, countP_eq_card_filter_range]
  have hsub : (Finset.Icc 0 (2 ^ N / 2)).card ≤
      ((Finset.range L.length).filter (fun i ↦ decide (L[i]! ≤ realMedian N h))).card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hi
    have hilt : i < L.length := lt_of_le_of_lt hhi hidx_lt
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hilt, decide_eq_true ?_⟩
    rw [hmed_eq, getElem!_pos L i hilt]
    rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted _ _ hilt hidx_lt hlt
  rw [Nat.card_Icc] at hsub
  have hhalf : 2 ^ (N - 1) ≤ 2 ^ N / 2 + 1 := by
    cases N with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ', Nat.mul_div_cancel_left _ (by omega)]
      omega
  exact hhalf.trans hsub

/-! ### Non-asymptotic and asymptotic lower bounds on total cost -/

private lemma sum_centeredBucketCount_Ico_eq_card_filter (h : List Bool → ℝ) (m : ℝ) {ε : ℝ}
    (hε : 0 < ε) (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ), centeredBucketCount h m ε N k =
      ((binGen N).filter (fun z ↦ m - ε * (K : ℝ) ≤ h z ∧ h z < m + ε * (K : ℝ))).card := by
  let S := Finset.Ico (-(K : ℤ)) (K : ℤ)
  have hmaps : (((binGen N).filter
      (fun z ↦ m - ε * (K : ℝ) ≤ h z ∧ h z < m + ε * (K : ℝ))) : Set (List Bool)).MapsTo
      (gridIndex (fun z ↦ h z - m) ε) S := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter] at hz
    obtain ⟨_, hlo, hhi⟩ := hz
    rw [Finset.mem_coe, Finset.mem_Ico, gridIndex_def]
    refine ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩
    · rw [le_div_iff₀ hε]
      push_cast
      linarith [mul_comm ε (K : ℝ)]
    · rw [div_lt_iff₀ hε]
      have hK_cast : ((K : ℤ) : ℝ) = (K : ℝ) := by norm_cast
      rw [hK_cast]
      linarith [mul_comm ε (K : ℝ)]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [centeredBucketCount_eq_card_filter_Ico h m hε N k]
  congr 1
  rw [Finset.filter_filter]
  refine Finset.filter_congr
    (p := fun z ↦ h z ∈ Set.Ico (m + ε * (k : ℝ)) (m + ε * ((k : ℝ) + 1)))
    (q := fun z ↦ (m - ε * (K : ℝ) ≤ h z ∧ h z < m + ε * (K : ℝ)) ∧
      gridIndex (fun z ↦ h z - m) ε z = k)
    fun z hz ↦ ?_
  rw [Set.mem_Ico]
  obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
  have hk_lo' : -(K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hk_hi' : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk_hi
  have _ : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  constructor
  · rintro ⟨hlo, hhi⟩
    have hidx := (gridIndex_eq_iff_mem_Ico (fun w ↦ h w - m) hε z k).mpr
      (Set.mem_Ico.mpr ⟨by linarith, by linarith⟩)
    refine ⟨⟨?_, ?_⟩, hidx⟩
    · nlinarith
    · nlinarith
  · rintro ⟨_, hidx⟩
    have hmem := (gridIndex_eq_iff_mem_Ico (fun w ↦ h w - m) hε z k).mp hidx
    rw [Set.mem_Ico] at hmem
    exact ⟨by linarith, by linarith⟩

private lemma bucket_quad_lower_of_le {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hK_le : K ≤ 2 ^ (N - 1)) {M : ℕ} (hM : 2 ^ (N - 1) ≤ M) :
    (2 : ℝ) ^ (2 * N - 3) / (K : ℝ) - (2 : ℝ) ^ (N - 1) ≤
      (M : ℝ) ^ 2 / (2 * (K : ℝ)) - (M : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_real : (K : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by exact_mod_cast hK_le
  have hM_real : (2 : ℝ) ^ (N - 1) ≤ (M : ℝ) := by exact_mod_cast hM
  let a : ℝ := (2 : ℝ) ^ (N - 1)
  let x : ℝ := (M : ℝ)
  have hpow : a ^ 2 / (2 * (K : ℝ)) = (2 : ℝ) ^ (2 * N - 3) / (K : ℝ) := by
    dsimp [a]
    have hexp : 2 * (N - 1) = (2 * N - 3) + 1 := by omega
    rw [← pow_mul, mul_comm (N - 1) 2, hexp, pow_succ]
    field_simp [hK_pos.ne']
  rw [← hpow]
  have hdiff : (x ^ 2 / (2 * (K : ℝ)) - x) - (a ^ 2 / (2 * (K : ℝ)) - a) =
      (x - a) * ((x + a) - 2 * (K : ℝ)) / (2 * (K : ℝ)) := by
    field_simp [hK_pos.ne']
    ring
  have hnum : 0 ≤ (x - a) * ((x + a) - 2 * (K : ℝ)) :=
    mul_nonneg (by dsimp [x, a]; linarith) (by dsimp [x, a]; linarith)
  have hfrac : 0 ≤ (x - a) * ((x + a) - 2 * (K : ℝ)) / (2 * (K : ℝ)) :=
    div_nonneg hnum (by positivity)
  linarith

/-- Non-asymptotic dichotomy lower bound: for any `N ≥ 2`, `0 < β`, `0 < ε`, `1 ≤ K`, and any
configuration `h`, `totalCost h β ε N` is at least the minimum of the `2 * K`-bucket repulsion
bound around `realMedian N h` and the spread-out cost bound `(1 / 32) * ε ^ 2 * K ^ 2`. -/
theorem totalCost_ge_bucket_or_spread (h : List Bool → ℝ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    min (β * ((2 : ℝ) ^ (2 * N - 3) / (K : ℝ) - (2 : ℝ) ^ (N - 1)))
        ((1 / 32 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2) ≤
      totalCost h β ε N := by
  by_cases hK_gt : 2 ^ (N - 1) < K
  · refine min_le_of_left_le ?_
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_real : (2 : ℝ) ^ (N - 1) < (K : ℝ) := by exact_mod_cast hK_gt
    have hnum_lt : (2 : ℝ) ^ (2 * N - 3) < (2 : ℝ) ^ (N - 1) * (K : ℝ) := by
      have hpow_le : (2 : ℝ) ^ (2 * N - 3) ≤ (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (N - 1) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact lt_of_le_of_lt hpow_le (mul_lt_mul_of_pos_left hK_real (by positivity))
    have hneg : (2 : ℝ) ^ (2 * N - 3) / (K : ℝ) - (2 : ℝ) ^ (N - 1) < 0 := by
      rw [sub_lt_zero, div_lt_iff₀ hK_pos]
      exact hnum_lt
    have hleft_le : β * ((2 : ℝ) ^ (2 * N - 3) / (K : ℝ) - (2 : ℝ) ^ (N - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ.le hneg.le
    exact hleft_le.trans (totalCost_nonneg h hβ.le ε N)
  · push Not at hK_gt
    let m := realMedian N h
    let S := Finset.Ico (-(K : ℤ)) (K : ℤ)
    let B_in := (binGen N).filter (fun z ↦ m - ε * (K : ℝ) ≤ h z ∧ h z < m + ε * (K : ℝ))
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hsum_in : ∑ k ∈ S, centeredBucketCount h m ε N k = B_in.card :=
      sum_centeredBucketCount_Ico_eq_card_filter h m hε N hK
    by_cases hhalf : 2 ^ (N - 1) ≤ B_in.card
    · refine min_le_of_left_le
        ((?_ : _ ≤ repulsionCost h β ε N).trans (repulsionCost_le_totalCost h β ε N))
      have hrep := mul_sum_centeredBucketCount_mul_pred_le_repulsionCost h m hβ.le hε N S
      have hcs : ((∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ)) ^ 2) ≤
          (S.card : ℝ) * ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
          (fun k ↦ (centeredBucketCount h m ε N k : ℝ))
        simpa using h1
      have hcardS : (S.card : ℝ) = 2 * (K : ℝ) := by
        have hsc : S.card = 2 * K := by
          dsimp [S]
          rw [Int.card_Ico]
          omega
        exact_mod_cast hsc
      have hsum_cast : ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) = (B_in.card : ℝ) := by
        exact_mod_cast hsum_in
      rw [hcardS, hsum_cast] at hcs
      have hsq_div : (B_in.card : ℝ) ^ 2 / (2 * (K : ℝ)) ≤
          ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) ^ 2 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hsum_pred : (B_in.card : ℝ) ^ 2 / (2 * (K : ℝ)) - (B_in.card : ℝ) ≤
          ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) *
            ((centeredBucketCount h m ε N k : ℝ) - 1) := by
        have hrew : ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) *
              ((centeredBucketCount h m ε N k : ℝ) - 1) =
            (∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) ^ 2) -
              ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew, hsum_cast]
        linarith
      have hquad := bucket_quad_lower_of_le hN hK hK_gt hhalf
      exact (mul_le_mul_of_nonneg_left (hquad.trans hsum_pred) hβ.le).trans hrep
    · push Not at hhalf
      refine min_le_of_right_le
        ((?_ : _ ≤ spreadCost h N).trans (spreadCost_le_totalCost h hβ.le ε N))
      have hspread_id : ((1 / 2 : ℝ) * ε * (K : ℝ)) ^ 2 * (2 : ℝ) ^ (N - 2) =
          ((1 / 32 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2) * (2 : ℝ) ^ (N + 1) := by
        have hexp : N + 1 = (N - 2) + 3 := by omega
        rw [hexp, pow_add]
        ring
      have hspread_id' : ((1 / 2 : ℝ) * ε * (K : ℝ)) ^ 2 * (2 : ℝ) ^ (N - 1) =
          ((1 / 16 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2) * (2 : ℝ) ^ (N + 1) := by
        have hexp : N + 1 = (N - 1) + 2 := by omega
        rw [hexp, pow_add]
        ring
      have hR_nonneg : 0 ≤ (1 / 2 : ℝ) * ε * (K : ℝ) := by positivity
      by_cases hmed_hi : (1 / 2 : ℝ) * ε * (K : ℝ) ≤ m - h []
      · let P := (binGen N).filter (fun z ↦ m ≤ h z)
        have hP_card : 2 ^ (N - 1) ≤ P.card := card_binGen_filter_realMedian_le N h
        have hP_ne : P.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hP_card)
        have hlow : ∀ z ∈ P, (1 / 2 : ℝ) * ε * (K : ℝ) ≤ h z - h [] := by
          intro z hz
          have hzm : m ≤ h z := (Finset.mem_filter.mp hz).2
          linarith
        have hsc := spreadCost_ge_of_subset_lower h (Finset.filter_subset _ _) hP_ne hR_nonneg hlow
        have hcard_real : (2 : ℝ) ^ (N - 1) ≤ (P.card : ℝ) := by exact_mod_cast hP_card
        have h1 : ((1 / 2 : ℝ) * ε * (K : ℝ)) ^ 2 * (2 : ℝ) ^ (N - 1) ≤
            (2 : ℝ) ^ (N + 1) * spreadCost h N :=
          (mul_le_mul_of_nonneg_left hcard_real (sq_nonneg _)).trans hsc
        rw [hspread_id'] at h1
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
        have h2 : (1 / 16 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2 ≤ spreadCost h N := by nlinarith
        have h3 : (1 / 32 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ε, sq_nonneg (K : ℝ)]
        linarith
      · by_cases hmed_lo : (1 / 2 : ℝ) * ε * (K : ℝ) ≤ h [] - m
        · let P := (binGen N).filter (fun z ↦ h z ≤ m)
          have hP_card : 2 ^ (N - 1) ≤ P.card := card_binGen_filter_le_realMedian N h
          have hP_ne : P.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hP_card)
          have hup : ∀ z ∈ P, (1 / 2 : ℝ) * ε * (K : ℝ) ≤ h [] - h z := by
            intro z hz
            have hzm : h z ≤ m := (Finset.mem_filter.mp hz).2
            linarith
          have hsc := spreadCost_ge_of_subset_upper h (Finset.filter_subset _ _) hP_ne hR_nonneg hup
          have hcard_real : (2 : ℝ) ^ (N - 1) ≤ (P.card : ℝ) := by exact_mod_cast hP_card
          have h1 : ((1 / 2 : ℝ) * ε * (K : ℝ)) ^ 2 * (2 : ℝ) ^ (N - 1) ≤
              (2 : ℝ) ^ (N + 1) * spreadCost h N :=
            (mul_le_mul_of_nonneg_left hcard_real (sq_nonneg _)).trans hsc
          rw [hspread_id'] at h1
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
          have h2 : (1 / 16 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2 ≤ spreadCost h N := by nlinarith
          have h3 : (1 / 32 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2 ≤
              (1 / 16 : ℝ) * ε ^ 2 * (K : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ε, sq_nonneg (K : ℝ)]
          linarith
        · push Not at hmed_hi hmed_lo
          let B_out := (binGen N).filter
            (fun z ↦
              ¬ (m - ε * (K : ℝ) ≤ h z ∧ h z < m + ε * (K : ℝ)))
          let B_hi := (binGen N).filter (fun z ↦ m + ε * (K : ℝ) ≤ h z)
          let B_lo := (binGen N).filter (fun z ↦ h z < m - ε * (K : ℝ))
          have hpart : B_in.card + B_out.card = 2 ^ N := by
            rw [← card_binGen N]
            exact Finset.card_filter_add_card_filter_not _
          have hout_gt : 2 ^ (N - 1) < B_out.card := by
            have hexp : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
              have h1 : N = (N - 1) + 1 := by omega
              conv_lhs => rw [h1, pow_succ']
              omega
            omega
          have hout_sub : B_out ⊆ B_hi ∪ B_lo := by
            intro z hz
            obtain ⟨hz_gen, hnot⟩ := Finset.mem_filter.mp hz
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hlt : h z < m - ε * (K : ℝ)
            · exact Or.inr ⟨hz_gen, hlt⟩
            · push Not at hlt
              refine Or.inl ⟨hz_gen, ?_⟩
              by_contra hlt2
              push Not at hlt2
              exact hnot ⟨hlt, hlt2⟩
          have hcard_le : B_out.card ≤ B_hi.card + B_lo.card :=
            (Finset.card_le_card hout_sub).trans (Finset.card_union_le _ _)
          have hsplit2 : 2 ^ (N - 1) = 2 ^ (N - 2) + 2 ^ (N - 2) := by
            have h1 : N - 1 = (N - 2) + 1 := by omega
            conv_lhs => rw [h1, pow_succ']
            omega
          have hbranch : 2 ^ (N - 2) ≤ B_hi.card ∨ 2 ^ (N - 2) ≤ B_lo.card := by omega
          rcases hbranch with hhi_ge | hlo_ge
          · have hne : B_hi.Nonempty :=
              Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hhi_ge)
            have hlow : ∀ z ∈ B_hi, (1 / 2 : ℝ) * ε * (K : ℝ) ≤ h z - h [] := by
              intro z hz
              have hzm : m + ε * (K : ℝ) ≤ h z := (Finset.mem_filter.mp hz).2
              linarith
            have hsc :=
              spreadCost_ge_of_subset_lower h (Finset.filter_subset _ _) hne hR_nonneg hlow
            have hcard_real : (2 : ℝ) ^ (N - 2) ≤ (B_hi.card : ℝ) := by exact_mod_cast hhi_ge
            have h1 : ((1 / 2 : ℝ) * ε * (K : ℝ)) ^ 2 * (2 : ℝ) ^ (N - 2) ≤
                (2 : ℝ) ^ (N + 1) * spreadCost h N :=
              (mul_le_mul_of_nonneg_left hcard_real (sq_nonneg _)).trans hsc
            rw [hspread_id] at h1
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
            nlinarith
          · have hne : B_lo.Nonempty :=
              Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hlo_ge)
            have hup : ∀ z ∈ B_lo, (1 / 2 : ℝ) * ε * (K : ℝ) ≤ h [] - h z := by
              intro z hz
              have hzm : h z < m - ε * (K : ℝ) := (Finset.mem_filter.mp hz).2
              linarith
            have hsc :=
              spreadCost_ge_of_subset_upper h (Finset.filter_subset _ _) hne hR_nonneg hup
            have hcard_real : (2 : ℝ) ^ (N - 2) ≤ (B_lo.card : ℝ) := by exact_mod_cast hlo_ge
            have h1 : ((1 / 2 : ℝ) * ε * (K : ℝ)) ^ 2 * (2 : ℝ) ^ (N - 2) ≤
                (2 : ℝ) ^ (N + 1) * spreadCost h N :=
              (mul_le_mul_of_nonneg_left hcard_real (sq_nonneg _)).trans hsc
            rw [hspread_id] at h1
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
            nlinarith

private lemma rpow_scale_cubed {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 =
      (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
  have h1 : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ (2 * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * (N : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, h1, h2]

private lemma eps_sq_mul_rpow_scale_sq {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 =
      (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  have hpow2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [mul_pow, hpow2, ← mul_assoc]
  congr 1
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  have hlhs : (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (β * ε) ^ 2 := by
    have hcube : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3
        = (ε ^ 2) ^ 3 * (((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by ring
      _ = (ε ^ 2) ^ 3 * (β / ε ^ 2) ^ 2 := by rw [hcube]
      _ = (β * ε) ^ 2 := by field_simp [hε.ne']
  have hrhs : ((β * ε) ^ ((2 : ℝ) / 3)) ^ 3 = (β * ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  dsimp only
  rw [hlhs, hrhs]

/-- Non-asymptotic universal lower bound on `totalCost`: for all
`N ≥ 4` and `0 < β`, `0 < ε` in the window `2 ^ (-(2 * N : ℤ)) ≤ β / ε ^ 2 ≤ 2 ^ ((N : ℤ) - 9)`,
any configuration `h` satisfies
`(1 / 128) * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3) ≤ totalCost h β ε N`. -/
theorem totalCost_ge_const_mul (h : List Bool → ℝ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 4 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9)) :
    (1 / 128 : ℝ) * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) ≤
      totalCost h β ε N := by
  let x : ℝ := (β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hx3 : x ^ 3 = (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := rpow_scale_cubed hβ hε N
  have hx_ge_one : 1 ≤ x := by
    have h1 : (1 : ℝ) ^ 3 ≤ x ^ 3 := by
      rw [one_pow, hx3]
      have hmul := mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * N))
      have hpow : (2 : ℝ) ^ (-(2 * (N : ℤ))) * (2 : ℝ) ^ (2 * N) = 1 := by
        rw [← zpow_natCast (2 : ℝ) (2 * N), ← zpow_add₀ (by norm_num)]
        have hexp : -(2 * (N : ℤ)) + ((2 * N : ℕ) : ℤ) = 0 := by omega
        rw [hexp, zpow_zero]
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  have hx_le_pow : x ≤ (2 : ℝ) ^ (N - 3) := by
    have h1 : x ^ 3 ≤ ((2 : ℝ) ^ (N - 3)) ^ 3 := by
      rw [hx3]
      have hmul := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * N))
      have hpow : (2 : ℝ) ^ ((N : ℤ) - 9) * (2 : ℝ) ^ (2 * N) = ((2 : ℝ) ^ (N - 3)) ^ 3 := by
        rw [← zpow_natCast (2 : ℝ) (2 * N), ← zpow_add₀ (by norm_num),
          ← zpow_natCast (2 : ℝ) (N - 3), ← zpow_natCast ((2 : ℝ) ^ ((N - 3 : ℕ) : ℤ)) 3,
          ← zpow_mul]
        congr 1
        omega
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  let K : ℕ := ⌊x⌋₊
  have hK_ge_one : 1 ≤ K := Nat.floor_pos.mpr hx_ge_one
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge_one
  have hK_le_x : (K : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hK_ge_half : (1 / 2 : ℝ) * x ≤ (K : ℝ) := by
    have hlt : x < (K : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_one
    linarith
  have hdich := totalCost_ge_bucket_or_spread h hβ hε (by omega : 2 ≤ N) hK_ge_one
  have hscale : ε ^ 2 * x ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    eps_sq_mul_rpow_scale_sq hβ hε N
  rw [mul_assoc, ← hscale]
  refine le_trans (le_min ?_ ?_) hdich
  · have hK_le_pow : (K : ℝ) ≤ (2 : ℝ) ^ (N - 3) := hK_le_x.trans hx_le_pow
    have hhalf_term : (2 : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * N - 3) / (K : ℝ)) := by
      have hdiv2 : 2 * (2 : ℝ) ^ (N - 1) ≤ (2 : ℝ) ^ (2 * N - 3) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        have hpow : (2 : ℝ) ^ (N - 1) * (K : ℝ) ≤ (2 : ℝ) ^ (2 * N - 4) := by
          calc (2 : ℝ) ^ (N - 1) * (K : ℝ)
              ≤ (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (N - 3) :=
                mul_le_mul_of_nonneg_left hK_le_pow (by positivity)
            _ = (2 : ℝ) ^ (2 * N - 4) := by
                rw [← pow_add]
                congr 1
                omega
        have hexp : (2 : ℝ) ^ (2 * N - 3) = 2 * (2 : ℝ) ^ (2 * N - 4) := by
          have h1 : 2 * N - 3 = (2 * N - 4) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']
        linarith
      linarith
    have hsub_ge : (2 : ℝ) ^ (2 * N - 4) / (K : ℝ) ≤
        (2 : ℝ) ^ (2 * N - 3) / (K : ℝ) - (2 : ℝ) ^ (N - 1) := by
      have hexp : (2 : ℝ) ^ (2 * N - 3) = 2 * (2 : ℝ) ^ (2 * N - 4) := by
        have h1 : 2 * N - 3 = (2 * N - 4) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      linarith [show (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * N - 3) / (K : ℝ)) =
        (2 : ℝ) ^ (2 * N - 4) / (K : ℝ) by rw [hexp]; ring]
    have hdiv_x : β * ((2 : ℝ) ^ (2 * N - 4) / x) ≤ β * ((2 : ℝ) ^ (2 * N - 4) / (K : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      exact div_le_div_of_nonneg_left (by positivity) hK_pos hK_le_x
    have hrel : β * ((2 : ℝ) ^ (2 * N - 4) / x) =
        (1 / 16 : ℝ) * (ε ^ 2 * x ^ 2) := by
      have hexp : (2 : ℝ) ^ (2 * N) = 16 * (2 : ℝ) ^ (2 * N - 4) := by
        have h1 : 2 * N = (2 * N - 4) + 4 := by omega
        conv_lhs => rw [h1, pow_add]
        ring
      have hcube_eq : ε ^ 2 * x ^ 3 = β * (2 : ℝ) ^ (2 * N) := by
        rw [hx3]
        field_simp [hε.ne']
      apply mul_left_cancel₀ hx_pos.ne'
      calc x * (β * ((2 : ℝ) ^ (2 * N - 4) / x))
          = β * (2 : ℝ) ^ (2 * N - 4) := by field_simp [hx_pos.ne']
        _ = (1 / 16 : ℝ) * (β * (2 : ℝ) ^ (2 * N)) := by rw [hexp]; ring
        _ = (1 / 16 : ℝ) * (ε ^ 2 * x ^ 3) := by rw [hcube_eq]
        _ = x * ((1 / 16 : ℝ) * (ε ^ 2 * x ^ 2)) := by ring
    have h_eighth : (1 / 128 : ℝ) * (ε ^ 2 * x ^ 2) ≤ (1 / 16 : ℝ) * (ε ^ 2 * x ^ 2) := by
      nlinarith [sq_nonneg ε, sq_nonneg x]
    linarith [mul_le_mul_of_nonneg_left hsub_ge hβ.le]
  · have hsq : ((1 / 2 : ℝ) * x) ^ 2 ≤ (K : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hK_ge_half 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (1 / 32 : ℝ) * ε ^ 2)
    linarith [show (1 / 32 : ℝ) * ε ^ 2 * ((1 / 2 : ℝ) * x) ^ 2 =
      (1 / 128 : ℝ) * (ε ^ 2 * x ^ 2) by ring]

/-- Asymptotic large-`N` version of the lower bound on `totalCost` for fixed positive parameters
`β, ε > 0`. -/
theorem totalCost_ge_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : List Bool → ℝ,
      (1 / 128 : ℝ) * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) ≤
        totalCost h β ε N := by
  have hr_pos : 0 < β / ε ^ 2 := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (β / ε ^ 2)⁻¹
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (β / ε ^ 2)
  refine ⟨max 4 (max M₁ (M₂ + 9)), fun N hN h ↦ ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNM₁ : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM₂ : M₂ + 9 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2 := by
    have hpow : (β / ε ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * N) := by
      have h1 : (M₁ : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
        have hnat : M₁ ≤ 2 ^ (2 * N) :=
          le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
            (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat
      linarith
    have hinv := inv_anti₀ (inv_pos.mpr hr_pos) hpow
    rw [inv_inv, ← zpow_natCast (2 : ℝ) (2 * N), ← zpow_neg] at hinv
    simpa using hinv
  have hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ ((N : ℤ) - 9) := by
    have hnat : M₂ ≤ 2 ^ (N - 9) :=
      le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_right (by omega) (by omega))
    have hreal : (M₂ : ℝ) ≤ (2 : ℝ) ^ (N - 9) := by exact_mod_cast hnat
    have hzpow : (2 : ℝ) ^ (N - 9) = (2 : ℝ) ^ ((N : ℤ) - 9) := by
      rw [← zpow_natCast (2 : ℝ) (N - 9)]
      congr 1
      omega
    linarith
  exact totalCost_ge_const_mul h hβ hε hN4 hlo hhi

/-! ### Tail-concentration bound for configurations with bounded spread-out cost -/

private lemma tail_threshold_sq_mul {C β ε δ : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε)
    (hδ : 0 < δ) (N : ℕ) :
    (((2 * Real.sqrt C + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
        (β * ε) ^ ((1 : ℝ) / 3) / δ) ^ 2) * ((1 / 2 : ℝ) * δ * (2 : ℝ) ^ N) =
      ((2 * Real.sqrt C + 1) ^ 2 / (2 * δ)) *
        ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) * (2 : ℝ) ^ N := by
  have h1 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have h2 : ((β * ε) ^ ((1 : ℝ) / 3)) ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hexp : (((2 * Real.sqrt C + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
        (β * ε) ^ ((1 : ℝ) / 3) / δ) ^ 2) * ((1 / 2 : ℝ) * δ * (2 : ℝ) ^ N) =
      ((2 * Real.sqrt C + 1) ^ 2 / (2 * δ)) *
        (((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 * ((β * ε) ^ ((1 : ℝ) / 3)) ^ 2) *
        (2 : ℝ) ^ N := by
    field_simp [hδ.ne']
  rw [hexp, h1, h2]
  ring

/-- Tail-concentration bound (`\label{main.3}(iii)`): for any rooted configuration `h` (`h [] = 0`),
horizon `N`, `0 < δ`, and positive `C, β, ε`, if
`spreadCost h N ≤ C * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3)`, then at most `δ * 2 ^ N` particles at
generation `N` lie strictly outside `[-R, R]` where
`R = (2 * Real.sqrt C + 1) * 2 ^ (2 * N / 3) * (β * ε) ^ (1 / 3) / δ`. -/
theorem card_abs_gt_le_of_spreadCost_le {h : List Bool → ℝ} (hroot : h [] = 0) (N : ℕ)
    {δ C β ε : ℝ} (hδ_pos : 0 < δ) (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε)
    (hspr : spreadCost h N ≤
      C * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) :
    (((binGen N).filter
        (fun z ↦ (2 * Real.sqrt C + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
          (β * ε) ^ ((1 : ℝ) / 3) / δ < |h z|)).card : ℝ) ≤
      δ * (2 : ℝ) ^ N := by
  by_cases hδ_le : δ ≤ 1
  swap
  · push Not at hδ_le
    have hcard : (((binGen N).filter
        (fun z ↦ (2 * Real.sqrt C + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
          (β * ε) ^ ((1 : ℝ) / 3) / δ < |h z|)).card : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_binGen N)
    exact hcard.trans (le_mul_of_one_le_left (by positivity) hδ_le.le)
  let R : ℝ := (2 * Real.sqrt C + 1) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) *
    (β * ε) ^ ((1 : ℝ) / 3) / δ
  let P_gt := (binGen N).filter (fun z ↦ R < |h z|)
  change (P_gt.card : ℝ) ≤ δ * (2 : ℝ) ^ N
  by_contra hgt
  push Not at hgt
  have hR_pos : 0 < R := by
    dsimp [R]
    have h1 : 0 < 2 * Real.sqrt C + 1 := by positivity
    have h2 : 0 < (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (β * ε) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    exact div_pos (mul_pos (mul_pos h1 h2) h3) hδ_pos
  let P_pos := P_gt.filter (fun z ↦ 0 ≤ h z)
  let P_neg := P_gt.filter (fun z ↦ ¬ 0 ≤ h z)
  have hpart : P_pos.card + P_neg.card = P_gt.card :=
    Finset.card_filter_add_card_filter_not _
  have hpart_real : (P_pos.card : ℝ) + (P_neg.card : ℝ) = (P_gt.card : ℝ) := by exact_mod_cast hpart
  have hcoeff : 2 * C < (2 * Real.sqrt C + 1) ^ 2 / (2 * δ) := by
    have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
    have hsqrt_nonneg : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    have hnum : 4 * C < (2 * Real.sqrt C + 1) ^ 2 := by
      have hexp : (2 * Real.sqrt C + 1) ^ 2 = 4 * Real.sqrt C ^ 2 + 4 * Real.sqrt C + 1 := by ring
      rw [hexp, hsqC]
      linarith
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hscale_pos : 0 < (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hrhs_bound : (2 : ℝ) ^ (N + 1) * spreadCost h N ≤
      2 * C * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) * (2 : ℝ) ^ N := by
    calc (2 : ℝ) ^ (N + 1) * spreadCost h N
        ≤ (2 : ℝ) ^ (N + 1) *
            (C * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hspr (by positivity)
      _ = 2 * C * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) * (2 : ℝ) ^ N := by
          rw [pow_succ']
          ring
  have hstrict :
      2 * C * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) * (2 : ℝ) ^ N <
        ((2 * Real.sqrt C + 1) ^ 2 / (2 * δ)) *
          ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) * (2 : ℝ) ^ N :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcoeff hscale_pos) (by positivity)
  have hid : R ^ 2 * ((1 / 2 : ℝ) * δ * (2 : ℝ) ^ N) =
      ((2 * Real.sqrt C + 1) ^ 2 / (2 * δ)) *
        ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) * (2 : ℝ) ^ N :=
    tail_threshold_sq_mul hC hβ hε hδ_pos N
  have hbranch : (1 / 2 : ℝ) * δ * (2 : ℝ) ^ N < (P_pos.card : ℝ) ∨
      (1 / 2 : ℝ) * δ * (2 : ℝ) ^ N < (P_neg.card : ℝ) := by
    by_contra hboth
    push Not at hboth
    linarith
  rcases hbranch with hpos_gt | hneg_gt
  · have hP_pos_ne : P_pos.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (P_pos.card : ℝ) := lt_trans (by positivity) hpos_gt
      exact Nat.cast_pos.mp this)
    have hP_pos_sub : P_pos ⊆ binGen N :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hlow : ∀ z ∈ P_pos, R ≤ h z - h [] := by
      intro z hz
      obtain ⟨hz_gt, hz_nn⟩ := Finset.mem_filter.mp hz
      have habs : R < |h z| := (Finset.mem_filter.mp hz_gt).2
      rw [abs_of_nonneg hz_nn] at habs
      linarith
    have hsc := spreadCost_ge_of_subset_lower h hP_pos_sub hP_pos_ne hR_pos.le hlow
    have hR2 : R ^ 2 * ((1 / 2 : ℝ) * δ * (2 : ℝ) ^ N) < R ^ 2 * (P_pos.card : ℝ) :=
      mul_lt_mul_of_pos_left hpos_gt (sq_pos_of_pos hR_pos)
    linarith
  · have hP_neg_ne : P_neg.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (P_neg.card : ℝ) := lt_trans (by positivity) hneg_gt
      exact Nat.cast_pos.mp this)
    have hP_neg_sub : P_neg ⊆ binGen N :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hup : ∀ z ∈ P_neg, R ≤ h [] - h z := by
      intro z hz
      obtain ⟨hz_gt, hz_neg⟩ := Finset.mem_filter.mp hz
      push Not at hz_neg
      have habs : R < |h z| := (Finset.mem_filter.mp hz_gt).2
      rw [abs_of_neg hz_neg] at habs
      linarith
    have hsc := spreadCost_ge_of_subset_upper h hP_neg_sub hP_neg_ne hR_pos.le hup
    have hR2 : R ^ 2 * ((1 / 2 : ℝ) * δ * (2 : ℝ) ^ N) < R ^ 2 * (P_neg.card : ℝ) :=
      mul_lt_mul_of_pos_left hneg_gt (sq_pos_of_pos hR_pos)
    linarith

end Papers.arxiv_2407_15533
