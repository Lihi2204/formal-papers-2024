module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "Bounds on MLDR Codes Over
   ℤ pt", arXiv:2408.11107, https://arxiv.org/abs/2408.11107, DOI:
   https://doi.org/10.1109/tit.2025.3579249. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11107.Defs
import PaperLib.InformationTheory.Coding.LeeMetric.WoodDivisibility

/-!
# Elementary Properties of $\Phi(n, k, p)$ and Wood Divisibility Corollaries

This module formalizes the second half of Section 3.1 of Tim L. Alderson, *"Bounds on MLDR Codes
Over $\mathbb{Z}_{p^t}$"* (`arXiv:2408.11107v3`, `MLDR_Codes_v2.tex` lines 538–602), under
standard Lean axioms:

* **Interval pigeonhole principle (`exists_mem_union_abs_sub_le_div`)**: for any $k \ge 2$,
  $m > 0$, and $k$-element subset $A \subseteq (0, m]$, the union
  $A \cup \{|a - b| \mid a, b \in A\}$ contains an element $x$ satisfying $0 < x \le m / k$
  (`\label{lem: interval min}`).
* **Elementary properties of $\Phi(n, k, p)$ (`mldrMaxLeeMinDist_prime_properties` and its six
  individual component theorems)**:
  1. $\Phi(k, k, p) = 1$ (`\label{pt: n=k}`),
  2. $\Phi(n, k, p) \le \Phi(n + 1, k, p)$ via coordinate repetition (`\label{pt: n+1 vs n}`),
  3. $\Phi(n, k + 1, p) \le \Phi(n, k, p)$ via $k$-dimensional subcodes (`\label{pt: k+1 vs k}`),
  4. $\Phi(k + 1, k, p) = 2$ when $p \in \{2, 3\}$ or $k \ge (p - 1) / 2$
     (`\label{pt: phi bush 2}`),
  5. $\Phi(k + 1, k, p) \le 2 + (p - 3) / (2 k)$ when $p \ge 5$ and $k < (p - 1) / 2$
     (`\label{pt: phi bush 3}`),
  6. $\Phi(n, 1, p) \le n \mu_p$, with equality only when $n = \alpha \cdot (p - 1) / 2$ for some
     integer $\alpha > 0$ (`\label{pt: Wood 1-d codes}`).
* **Wood divisibility and integrality gap (`half_sub_one_dvd_of_leeMinDist_eq_mul_avg`,
  `leeMinDist_le_hammingMinDist_mul_avg_sub_one`)**: for an odd prime $p$ and a nonzero linear
  code $C$ over $\mathbb{Z}_p$ of minimum Hamming distance $d$, equality $d_L(C) = d \mu_p$
  forces $(p - 1) / 2 \mid d$; when $p \equiv 3 \pmod 4$ or $d$ is even and
  $(p - 1) / 2 \nmid d$, $d_L(C) \le d \mu_p - 1$
  (`\label{lem: short code cannot meet mu bound}`).
* **Short-code strict upper bound (`mldrMaxLeeMinDist_lt_avgNonzeroLeeWeight_mul`)**: when
  $n \le k + (p - 5) / 2$, $\Phi(n, k, p) < \mu_p (n - k + 1)$.

## Main declarations

* `Papers.«arxiv-2408.11107».exists_mem_union_abs_sub_le_div`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_self_eq_one`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_le_succ_left`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_succ_right_le`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_succ_self_eq_two`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_succ_self_le`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_rank_one_le`
* `Papers.«arxiv-2408.11107».exists_pos_mul_of_mldrMaxLeeMinDist_rank_one_eq`
* `Papers.«arxiv-2408.11107».half_sub_one_dvd_of_mldrMaxLeeMinDist_rank_one_eq`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_prime_properties`
* `Papers.«arxiv-2408.11107».half_sub_one_dvd_of_leeMinDist_eq_mul_avg`
* `Papers.«arxiv-2408.11107».leeMinDist_le_hammingMinDist_mul_avg_sub_one`
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_lt_avgNonzeroLeeWeight_mul`

## Source correspondence

* `MLDR_Codes_v2.tex` lines 538–602:
  Lemma `\label{lem: interval min}`,
  Lemma `\label{lem: properties of Phi}` (`\label{pt: n=k}`, `\label{pt: n+1 vs n}`,
  `\label{pt: k+1 vs k}`, `\label{pt: phi bush 2}`, `\label{pt: phi bush 3}`,
  `\label{pt: Wood 1-d codes}`),
  Lemma `\label{lem: short code cannot meet mu bound}`, and the unlabelled short-code corollary
  at lines 590–599.
-/

public section

namespace Papers.arxiv_2408_11107

open TauCeti InformationTheory.Coding

/-! ### 1. Interval Pigeonhole Lemma -/

/-- For an integer `k ≥ 2`, a real `m > 0`, and a `k`-element subset `A ⊆ (0, m]`, the union
`A ∪ {|a - b| | a, b ∈ A}` contains a strictly positive element at most `m / k`. -/
theorem exists_mem_union_abs_sub_le_div {k : ℕ} (hk : 2 ≤ k) {m : ℝ} (hm : 0 < m)
    {A : Finset ℝ} (hA_sub : (A : Set ℝ) ⊆ Set.Ioc 0 m) (hA_card : A.card = k) :
    ∃ x ∈ (A : Set ℝ) ∪ {y : ℝ | ∃ a ∈ A, ∃ b ∈ A, y = |a - b|},
      0 < x ∧ x ≤ m / (k : ℝ) := by
  by_contra hno
  push Not at hno
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have ha_scaled : ∀ a : A, 1 < a.1 * (k : ℝ) / m ∧ a.1 * (k : ℝ) / m ≤ (k : ℝ) := by
    intro a
    obtain ⟨ha0, ham⟩ := hA_sub a.2
    have hgt : m / (k : ℝ) < a.1 := hno a.1 (Set.mem_union_left _ a.2) ha0
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hm, one_mul]
      exact (div_lt_iff₀ hk_pos).mp hgt
    · rw [div_le_iff₀ hm]
      nlinarith
  have hceil : ∀ a : A, 2 ≤ ⌈a.1 * (k : ℝ) / m⌉₊ ∧ ⌈a.1 * (k : ℝ) / m⌉₊ ≤ k := by
    intro a
    obtain ⟨hgt1, hlek⟩ := ha_scaled a
    refine ⟨?_, Nat.ceil_le.mpr hlek⟩
    by_contra hlt2
    have hle1 : (⌈a.1 * (k : ℝ) / m⌉₊ : ℝ) ≤ 1 := by exact_mod_cast (show _ ≤ 1 by omega)
    linarith [Nat.le_ceil (a.1 * (k : ℝ) / m)]
  let f : A → Fin (k - 1) := fun a ↦ ⟨⌈a.1 * (k : ℝ) / m⌉₊ - 2, by have := hceil a; omega⟩
  have hsub : ∀ a : A, m * (((f a : ℕ) : ℝ) + 1) < a.1 * (k : ℝ) ∧
      a.1 * (k : ℝ) ≤ m * (((f a : ℕ) : ℝ) + 2) := by
    intro a
    have hc_eq : ⌈a.1 * (k : ℝ) / m⌉₊ = (f a : ℕ) + 2 := by
      have := hceil a; dsimp only [f]; omega
    have hhi : a.1 * (k : ℝ) / m ≤ (((f a : ℕ) + 2 : ℕ) : ℝ) := hc_eq ▸ Nat.le_ceil _
    have hlo : (((f a : ℕ) + 1 : ℕ) : ℝ) < a.1 * (k : ℝ) / m := by
      by_contra hle; push Not at hle
      have := Nat.ceil_le.mpr hle; omega
    refine ⟨?_, ?_⟩
    · have h1 := (lt_div_iff₀ hm).mp hlo; push_cast at h1; linarith
    · have h2 := (div_le_iff₀ hm).mp hhi; push_cast at h2; linarith
  have hcard_lt : Fintype.card (Fin (k - 1)) < Fintype.card A := by
    rw [Fintype.card_fin, Fintype.card_coe, hA_card]; omega
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  obtain ⟨ha_lo, ha_hi⟩ := hsub a
  obtain ⟨hb_lo, hb_hi⟩ := hsub b
  rw [← hfab] at hb_lo hb_hi
  have hdiff_pos : 0 < |a.1 - b.1| := abs_sub_pos.mpr (Subtype.coe_ne_coe.mpr hab)
  have hdiff_lt : |a.1 - b.1| * (k : ℝ) < m := by
    have heq : |a.1 - b.1| * (k : ℝ) = |a.1 * (k : ℝ) - b.1 * (k : ℝ)| := by
      rw [← sub_mul, abs_mul, abs_of_pos hk_pos]
    rw [heq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmem : |a.1 - b.1| ∈ (A : Set ℝ) ∪ {y : ℝ | ∃ u ∈ A, ∃ v ∈ A, y = |u - v|} :=
    Set.mem_union_right _ ⟨a.1, a.2, b.1, b.2, rfl⟩
  linarith [((lt_div_iff₀ hk_pos).mpr hdiff_lt).le, hno |a.1 - b.1| hmem hdiff_pos]

/-! ### 2. Internal Helpers for Prime-Field Linear Codes and Systematic Rows -/

private lemma leeNorm_pi_single {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : ZMod q) :
    leeNorm (Pi.single i a) = ZMod.leeWeight a := by
  rw [leeNorm_def, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, ZMod.leeWeight_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma ne_bot_of_pos_finrank {F M : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    {C : Submodule F M} (hpos : 0 < Module.finrank F C) :
    C ≠ ⊥ := by
  rintro rfl
  simp at hpos

private lemma toAddSubgroup_ne_bot_of_ne_bot {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {C : Submodule R M} (hC : C ≠ ⊥) :
    C.toAddSubgroup ≠ ⊥ := by
  intro h
  apply hC
  ext x
  exact ⟨fun hx ↦ AddSubgroup.mem_bot.mp (h ▸ hx),
    fun hx ↦ (Submodule.mem_bot _).mp hx ▸ C.zero_mem⟩

private lemma nontrivial_coe_of_ne_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C : Submodule R M} (hC : C ≠ ⊥) :
    (C : Set M).Nontrivial := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff C).mp hC
  exact ⟨0, C.zero_mem, x, hx, hx0.symm⟩

private lemma leeMinDist_top_eq_one {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    Set.leeMinDist ((⊤ : LinearCode (ZMod p) (Fin k)) : Set (Fin k → ZMod p)) = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let e₀ : Fin k → ZMod p := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h i₀
  have hle : Set.leeMinDist ((⊤ : LinearCode (ZMod p) (Fin k)) : Set (Fin k → ZMod p)) ≤ 1 := by
    have h1 := Set.leeMinDist_le_leeNorm (E := ((⊤ : LinearCode (ZMod p) (Fin k)) : Set _))
      trivial trivial he₀
    rwa [leeNorm_pi_single, ZMod.leeWeight_one hp.two_le] at h1
  have hpos : 0 < Set.leeMinDist ((⊤ : LinearCode (ZMod p) (Fin k)) : Set (Fin k → ZMod p)) :=
    Set.leeMinDist_pos_iff.mpr ⟨0, trivial, e₀, trivial, he₀.symm⟩
  omega

/-- Linear map repeating coordinate `0` at the new final coordinate `Fin.last n`. -/
private def repCoordZero {n p : ℕ} (hn : 0 < n) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n + 1) → ZMod p) where
  toFun x := Fin.lastCases (x ⟨0, hn⟩) x
  map_add' x y := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c x := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma repCoordZero_injective {n p : ℕ} (hn : 0 < n) :
    Function.Injective (repCoordZero (p := p) hn) := by
  intro x y hxy; ext i
  simpa [repCoordZero] using congr_fun hxy (Fin.castSucc i)

private lemma leeNorm_le_leeNorm_repCoordZero {n p : ℕ} (hn : 0 < n) (x : Fin n → ZMod p) :
    leeNorm x ≤ leeNorm (repCoordZero hn x) := by
  rw [leeNorm_def (repCoordZero hn x), Fin.sum_univ_castSucc]
  simp [repCoordZero, leeNorm_def]

/-- Any `[k + 1, k]` linear code over `ZMod p` that fails to be MDS has minimum Lee distance at
most `1`. -/
private lemma leeMinDist_le_one_of_finrank_eq_of_not_isMDS {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {C : LinearCode (ZMod p) (Fin (k + 1))} (hdim : Module.finrank (ZMod p) C = k)
    (hnot : ¬ IsMDS C) :
    Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hC : C ≠ ⊥ := ne_bot_of_pos_finrank (by omega)
  have hsing := finrank_add_hammingMinDist_le_card_add_one hC
  rw [Fintype.card_fin, hdim] at hsing
  have hne2 : (C : Set (Fin (k + 1) → ZMod p)).hammingMinDist ≠ 2 := fun h2 ↦
    hnot ((isMDS_iff_of_ne_bot hC).mpr (by rw [Fintype.card_fin, hdim, h2]))
  have hpos : 0 < (C : Set (Fin (k + 1) → ZMod p)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr (nontrivial_coe_of_ne_bot hC)
  have hd1 : (C : Set (Fin (k + 1) → ZMod p)).hammingMinDist = 1 := by omega
  obtain ⟨x, hx, -, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (E := C.toAddSubgroup) (toAddSubgroup_ne_bot_of_ne_bot hC)
  have hwt1 : (Finset.univ.filter fun i : Fin (k + 1) ↦ x i ≠ 0).card = 1 :=
    hwt.trans hd1
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hwt1
  have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ x i ≠ 0) :=
    hi₀ ▸ Finset.mem_singleton_self i₀
  have hxi₀ : x i₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
  have hxj : ∀ j : Fin (k + 1), j ≠ i₀ → x j = 0 := fun j hj ↦ by
    by_contra hne
    have hmem' : j ∈ ({i₀} : Finset (Fin (k + 1))) :=
      hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact hj (Finset.mem_singleton.mp hmem')
  let y : Fin (k + 1) → ZMod p := (x i₀)⁻¹ • x
  have hy_eq : y = Pi.single i₀ 1 := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [y, inv_mul_cancel₀ hxi₀]
    · simp [y, hj, hxj j hj]
  have hy0 : y ≠ 0 := fun h ↦ by simpa [hy_eq] using congr_fun h i₀
  have hle := Set.leeMinDist_le_leeNorm (x := y) C.zero_mem (C.smul_mem _ hx) hy0
  rwa [hy_eq, leeNorm_pi_single, ZMod.leeWeight_one hp.two_le] at hle

private lemma sign_norm_val_eq_leeWeight {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {v : ZMod p}
    (hv : v ≠ 0) :
    let w : ZMod p := if v.val ≤ (p - 1) / 2 then v else -v
    w.val = ZMod.leeWeight v ∧ 1 ≤ w.val ∧ w.val ≤ (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hv_lt : v.val < p := v.val_lt
  have hv_pos : 1 ≤ v.val :=
    Nat.pos_of_ne_zero fun h0 ↦ hv ((ZMod.val_eq_zero v).mp h0)
  dsimp only
  split_ifs with hle
  · rw [ZMod.leeWeight_def]; omega
  · simp only [ZMod.neg_val, hv, ↓reduceIte, ZMod.leeWeight_def]; omega

private lemma leeWeight_sub_eq_abs_sub_of_val_le {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {a b : ZMod p} (ha : a.val ≤ (p - 1) / 2) (hb : b.val ≤ (p - 1) / 2) :
    (ZMod.leeWeight (a - b) : ℝ) = |(a.val : ℝ) - (b.val : ℝ)| := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hcase : ∀ u v : ZMod p, u.val ≤ (p - 1) / 2 → v.val ≤ u.val →
      ZMod.leeWeight (u - v) = u.val - v.val := by
    intro u v hu hvu
    have hcast : u - v = ((u.val - v.val : ℕ) : ZMod p) := by
      rw [sub_eq_iff_eq_add]
      calc u = (u.val : ZMod p) := (ZMod.natCast_zmod_val u).symm
        _ = ((u.val - v.val + v.val : ℕ) : ZMod p) := by rw [Nat.sub_add_cancel hvu]
        _ = ((u.val - v.val : ℕ) : ZMod p) + v := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega)]
    omega
  by_cases hba : b.val ≤ a.val
  · rw [hcase a b ha hba, Nat.cast_sub hba, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
  · have hab : a.val ≤ b.val := by omega
    rw [show a - b = -(b - a) by ring, ZMod.leeWeight_neg, hcase b a hb hab, Nat.cast_sub hab,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]

/-- Sign-normalized systematic generator rows for any `k`-dimensional MDS code of length `k + 1`
over `ZMod p` (`p > 2`). -/
private lemma exists_normalized_sysRows_of_isMDS {k p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {C : LinearCode (ZMod p) (Fin (k + 1))} (hdim : Module.finrank (ZMod p) C = k)
    (hmds : IsMDS C) :
    ∃ g : Fin k → Fin (k + 1) → ZMod p,
      (∀ r, g r ∈ C) ∧ (∀ r, g r ≠ 0) ∧
      (∀ r, 1 ≤ (g r (Fin.last k)).val ∧ (g r (Fin.last k)).val ≤ (p - 1) / 2) ∧
      (∀ r, leeNorm (g r) = 1 + (g r (Fin.last k)).val) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → g r₁ - g r₂ ∈ C ∧ g r₁ - g r₂ ≠ 0 ∧
        (leeNorm (g r₁ - g r₂) : ℝ) =
          2 + |((g r₁ (Fin.last k)).val : ℝ) - ((g r₂ (Fin.last k)).val : ℝ)|) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let s : Set (Fin (k + 1)) := Set.range (Fin.castSucc : Fin k → Fin (k + 1))
  have hs_ncard : s.ncard = Module.finrank (ZMod p) C := by
    rw [hdim, Set.ncard_range_of_injective (Fin.castSucc_injective k), Nat.card_fin]
  have hs : IsInformationSet C s :=
    (isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds s hs_ncard
  let idx : Fin k → s := fun r ↦ ⟨Fin.castSucc r, ⟨r, rfl⟩⟩
  let unitVec : Fin k → (s → ZMod p) := fun r ↦ Pi.single (idx r) 1
  let g₀ : Fin k → Fin (k + 1) → ZMod p := fun r ↦ (hs.equiv.symm (unitVec r)).1
  have hg₀_mem : ∀ r, g₀ r ∈ C := fun r ↦ (hs.equiv.symm (unitVec r)).2
  have hg₀_castSucc : ∀ r q : Fin k, g₀ r (Fin.castSucc q) = if q = r then 1 else 0 := by
    intro r q
    have happ := hs.equiv_symm_apply (unitVec r) (idx q)
    change g₀ r (Fin.castSucc q) = unitVec r (idx q) at happ
    have hidx_iff : idx q = idx r ↔ q = r :=
      ⟨fun h ↦ Fin.castSucc_injective k (congr_arg Subtype.val h), fun h ↦ h ▸ rfl⟩
    rw [happ]
    simp only [unitVec, Pi.single_apply, hidx_iff]
  have hg₀_ne : ∀ r, g₀ r ≠ 0 := fun r h0 ↦ by
    simpa [hg₀_castSucc] using congr_fun h0 (Fin.castSucc r)
  have hg₀_norm : ∀ r, leeNorm (g₀ r) = 1 + ZMod.leeWeight (g₀ r (Fin.last k)) := by
    intro r
    rw [leeNorm_def, Fin.sum_univ_castSucc, Finset.sum_eq_single r]
    · simp [hg₀_castSucc, ZMod.leeWeight_one hp.two_le]
    · intro q _ hqr; simp [hg₀_castSucc, hqr]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  have hg₀_last_ne : ∀ r, g₀ r (Fin.last k) ≠ 0 := by
    intro r hlast0
    have hle1 : Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) ≤ 1 := by
      have hle := Set.leeMinDist_le_leeNorm C.zero_mem (hg₀_mem r) (hg₀_ne r)
      rwa [hg₀_norm, hlast0, ZMod.leeWeight_zero, add_zero] at hle
    have hge2 : 2 ≤ Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) := by
      have hd_eq : (C : Set (Fin (k + 1) → ZMod p)).hammingMinDist = 2 := by
        rw [hmds.hammingMinDist_eq, Fintype.card_fin, hdim]; omega
      exact hd_eq ▸ Set.hammingMinDist_le_leeMinDist
    omega
  let sgn : Fin k → ZMod p := fun r ↦ if (g₀ r (Fin.last k)).val ≤ (p - 1) / 2 then 1 else -1
  let g : Fin k → Fin (k + 1) → ZMod p := fun r ↦ sgn r • g₀ r
  have hsgn_wt : ∀ r, ZMod.leeWeight (sgn r) = 1 := by
    intro r; dsimp only [sgn]; split_ifs
    · exact ZMod.leeWeight_one hp.two_le
    · rw [ZMod.leeWeight_neg, ZMod.leeWeight_one hp.two_le]
  have hsgn_ne : ∀ r, sgn r ≠ 0 := fun r ↦
    ZMod.leeWeight_pos_iff.mp (by rw [hsgn_wt]; exact Nat.zero_lt_one)
  have hg_val : ∀ r, (g r (Fin.last k)).val = ZMod.leeWeight (g₀ r (Fin.last k)) ∧
      1 ≤ (g r (Fin.last k)).val ∧ (g r (Fin.last k)).val ≤ (p - 1) / 2 := by
    intro r
    have hlast : g r (Fin.last k) = if (g₀ r (Fin.last k)).val ≤ (p - 1) / 2 then
        g₀ r (Fin.last k) else -g₀ r (Fin.last k) := by
      dsimp only [g, sgn]; split_ifs <;> simp
    rw [hlast]
    exact sign_norm_val_eq_leeWeight hp2 (hg₀_last_ne r)
  refine ⟨g, fun r ↦ C.smul_mem _ (hg₀_mem r), fun r ↦ smul_ne_zero (hsgn_ne r) (hg₀_ne r),
    fun r ↦ ⟨(hg_val r).2.1, (hg_val r).2.2⟩, ?_, ?_⟩
  · intro r
    have hnorm_eq : leeNorm (g r) = leeNorm (g₀ r) := by
      dsimp only [g, sgn]; split_ifs
      · rw [one_smul]
      · rw [neg_one_smul, leeNorm_neg]
    rw [hnorm_eq, hg₀_norm, ← (hg_val r).1]
  · intro r₁ r₂ hne
    have hsub_mem : g r₁ - g r₂ ∈ C :=
      C.sub_mem (C.smul_mem _ (hg₀_mem r₁)) (C.smul_mem _ (hg₀_mem r₂))
    have hsub_r₁ : (g r₁ - g r₂) (Fin.castSucc r₁) = sgn r₁ := by
      simp [g, hg₀_castSucc, hne]
    have hsub_r₂ : (g r₁ - g r₂) (Fin.castSucc r₂) = -sgn r₂ := by
      simp [g, hg₀_castSucc, hne.symm]
    have hsub_other : ∀ q : Fin k, q ≠ r₁ → q ≠ r₂ → (g r₁ - g r₂) (Fin.castSucc q) = 0 := by
      intro q hq1 hq2; simp [g, hg₀_castSucc, hq1, hq2]
    have hsub_ne : g r₁ - g r₂ ≠ 0 := fun h0 ↦
      hsgn_ne r₁ (hsub_r₁ ▸ congr_fun h0 (Fin.castSucc r₁))
    have hsum_castSucc :
        ∑ q : Fin k, ZMod.leeWeight ((g r₁ - g r₂) (Fin.castSucc q)) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
      have hrest : ∑ q ∈ (Finset.univ.erase r₁).erase r₂,
          ZMod.leeWeight ((g r₁ - g r₂) (Fin.castSucc q)) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          rw [hsub_other q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            (Finset.mem_erase.mp hq).1, ZMod.leeWeight_zero]
      rw [hrest, hsub_r₁, hsub_r₂, ZMod.leeWeight_neg, hsgn_wt, hsgn_wt]
      rfl
    refine ⟨hsub_mem, hsub_ne, ?_⟩
    rw [leeNorm_def, Fin.sum_univ_castSucc, hsum_castSucc, Nat.cast_add, Nat.cast_ofNat,
      Pi.sub_apply, leeWeight_sub_eq_abs_sub_of_val_le hp2 (hg_val r₁).2.2 (hg_val r₂).2.2]

/-! ### 3. Elementary Properties of $\Phi(n, k, p)$ -/

/-- When block length equals dimension (`n = k ≥ 1`) over `ZMod p` ($p$ prime),
$\Phi(k, k, p) = 1$. -/
theorem mldrMaxLeeMinDist_self_eq_one {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    mldrMaxLeeMinDist k k p 1 = 1 := by
  obtain ⟨C, hdim, hdist⟩ := exists_linearCode_prime_leeMinDist_eq (p := p) le_rfl
  have htop : C = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hdim)
  rw [← hdist, htop]
  exact leeMinDist_top_eq_one hk

/-- Monotonicity of $\Phi(n, k, p)$ in the block length: for prime $p$ and $1 \le k \le n$,
$\Phi(n, k, p) \le \Phi(n + 1, k, p)$. -/
theorem mldrMaxLeeMinDist_le_succ_left {n k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkn : k ≤ n) :
    mldrMaxLeeMinDist n k p 1 ≤ mldrMaxLeeMinDist (n + 1) k p 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : 0 < n := by omega
  obtain ⟨C, hdim, hdist⟩ := exists_linearCode_prime_leeMinDist_eq (p := p) hkn
  let f := repCoordZero (p := p) hn
  let C' : LinearCode (ZMod p) (Fin (n + 1)) := C.map f
  have hdim' : Module.finrank (ZMod p) C' = k := by
    rw [← (C.equivMapOfInjective f (repCoordZero_injective hn)).finrank_eq, hdim]
  have hC'_ne_bot : C' ≠ ⊥ := ne_bot_of_pos_finrank (by omega)
  have hle_dist : Set.leeMinDist (C : Set (Fin n → ZMod p)) ≤
      Set.leeMinDist (C' : Set (Fin (n + 1) → ZMod p)) := by
    rw [show (C' : Set (Fin (n + 1) → ZMod p)) = (C'.toAddSubgroup : Set _) from rfl,
      Set.le_leeMinDist_iff_leeNorm (toAddSubgroup_ne_bot_of_ne_bot hC'_ne_bot)]
    intro y hy hy0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hx0 : x ≠ 0 := by rintro rfl; exact hy0 (map_zero f)
    exact (Set.leeMinDist_le_leeNorm C.zero_mem hx hx0).trans
      (leeNorm_le_leeNorm_repCoordZero hn x)
  have hhi := leeMinDist_le_mldrMaxLeeMinDist_one C'
  rw [Fintype.card_fin, hdim'] at hhi
  exact hdist ▸ hle_dist.trans hhi

/-- Antitonicity of $\Phi(n, k, p)$ in the dimension: for prime $p$, $1 \le k$, and $k + 1 \le n$,
$\Phi(n, k + 1, p) \le \Phi(n, k, p)$. -/
theorem mldrMaxLeeMinDist_succ_right_le {n k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hkn : k + 1 ≤ n) :
    mldrMaxLeeMinDist n (k + 1) p 1 ≤ mldrMaxLeeMinDist n k p 1 := by
  obtain ⟨C, hdim, hdist⟩ :=
    exists_linearCode_prime_leeMinDist_eq (n := n) (k := k + 1) (p := p) hkn
  let b : Module.Basis (Fin (k + 1)) (ZMod p) C := Module.finBasisOfFinrankEq (ZMod p) C hdim
  let S : Submodule (ZMod p) C :=
    Submodule.span (ZMod p) (Set.range fun i : Fin k ↦ b (Fin.castSucc i))
  let C' : LinearCode (ZMod p) (Fin n) := S.map C.subtype
  have hli : LinearIndependent (ZMod p) (fun i : Fin k ↦ b (Fin.castSucc i)) :=
    b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective k)
  have hdim' : Module.finrank (ZMod p) C' = k := by
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hC'_ne_bot : C' ≠ ⊥ := ne_bot_of_pos_finrank (by omega)
  have hle_dist :
      Set.leeMinDist (C : Set (Fin n → ZMod p)) ≤ Set.leeMinDist (C' : Set (Fin n → ZMod p)) :=
    Set.leeMinDist_le_of_subset (nontrivial_coe_of_ne_bot hC'_ne_bot)
      (Submodule.map_subtype_le C S)
  have hhi := leeMinDist_le_mldrMaxLeeMinDist_one C'
  rw [Fintype.card_fin, hdim'] at hhi
  exact hdist ▸ hle_dist.trans hhi

/-- For prime $p$, $k \ge 1$, and either $p \in \{2, 3\}$ or $(p - 1) / 2 \le k$,
$\Phi(k + 1, k, p) = 2$. -/
theorem mldrMaxLeeMinDist_succ_self_eq_two {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (h : (p = 2 ∨ p = 3) ∨ ((p : ℚ) - 1) / 2 ≤ (k : ℚ)) :
    mldrMaxLeeMinDist (k + 1) k p 1 = 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlo : 2 ≤ mldrMaxLeeMinDist (k + 1) k p 1 := by
    let C₀ := singleParityCheckCode (ZMod p) (Fin (k + 1))
    have hcard : 2 ≤ Fintype.card (Fin (k + 1)) := by rw [Fintype.card_fin]; omega
    have hdim₀ : Module.finrank (ZMod p) C₀ = k := by simp [C₀, finrank_singleParityCheckCode]
    have hd₀ : Set.hammingMinDist (C₀ : Set (Fin (k + 1) → ZMod p)) = 2 :=
      hammingMinDist_singleParityCheckCode hcard
    have h1 : 2 ≤ Set.leeMinDist (C₀ : Set (Fin (k + 1) → ZMod p)) :=
      hd₀ ▸ Set.hammingMinDist_le_leeMinDist
    have h2 := leeMinDist_le_mldrMaxLeeMinDist_one C₀
    rw [Fintype.card_fin, hdim₀] at h2
    exact h1.trans h2
  obtain ⟨C, hdim, hdist⟩ :=
    exists_linearCode_prime_leeMinDist_eq (n := k + 1) (k := k) (p := p) (Nat.le_succ k)
  refine le_antisymm ?_ hlo
  rw [← hdist]
  by_cases hmds : IsMDS C
  · rcases h with hp23 | hkp
    · rw [Set.leeMinDist_eq_hammingMinDist_of_le_three hp23, hmds.hammingMinDist_eq,
        Fintype.card_fin, hdim]
      omega
    · by_cases hp3 : p ≤ 3
      · have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
        rw [Set.leeMinDist_eq_hammingMinDist_of_le_three hp23, hmds.hammingMinDist_eq,
          Fintype.card_fin, hdim]
        omega
      · obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
        have hhalf_le : (p - 1) / 2 ≤ k := by
          have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
          have hm_le : m ≤ k := Nat.cast_le.mp (show (m : ℚ) ≤ (k : ℚ) by linarith)
          omega
        obtain ⟨g, hg_mem, hg_ne, hg_val, hg_norm, hg_diff⟩ :=
          exists_normalized_sysRows_of_isMDS (by omega) hdim hmds
        by_cases hex1 : ∃ r : Fin k, (g r (Fin.last k)).val = 1
        · obtain ⟨r, hr1⟩ := hex1
          have hle := Set.leeMinDist_le_leeNorm C.zero_mem (hg_mem r) (hg_ne r)
          rwa [hg_norm r, hr1] at hle
        · push Not at hex1
          let I := Finset.Icc 2 ((p - 1) / 2)
          let φ : Fin k → I := fun r ↦ ⟨(g r (Fin.last k)).val,
            Finset.mem_Icc.mpr ⟨by have := (hg_val r).1; have := hex1 r; omega, (hg_val r).2⟩⟩
          have hcard_lt : Fintype.card I < Fintype.card (Fin k) := by
            rw [Fintype.card_coe, Nat.card_Icc, Fintype.card_fin]; omega
          obtain ⟨r₁, r₂, hr_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
          have hval_eq : (g r₁ (Fin.last k)).val = (g r₂ (Fin.last k)).val :=
            congr_arg Subtype.val hφ_eq
          obtain ⟨hsub_mem, hsub_ne, hsub_norm⟩ := hg_diff r₁ r₂ hr_ne
          rw [hval_eq, sub_self, abs_zero, add_zero] at hsub_norm
          have hnorm2 : leeNorm (g r₁ - g r₂) = 2 := by exact_mod_cast hsub_norm
          exact hnorm2 ▸ Set.leeMinDist_le_leeNorm C.zero_mem hsub_mem hsub_ne
  · exact (leeMinDist_le_one_of_finrank_eq_of_not_isMDS hk hdim hmds).trans (by norm_num)

/-- For prime $p \ge 5$, $k \ge 1$, and $k < (p - 1) / 2$,
$\Phi(k + 1, k, p) \le 2 + (p - 3) / (2 k)$. -/
theorem mldrMaxLeeMinDist_succ_self_le {k p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hkp : (k : ℚ) < ((p : ℚ) - 1) / 2) :
    (mldrMaxLeeMinDist (k + 1) k p 1 : ℚ) ≤ 2 + ((p : ℚ) - 3) / (2 * (k : ℚ)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hkm : k + 1 ≤ m := by
    have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
    have hlt_nat : k < m := Nat.cast_lt.mp (show (k : ℚ) < (m : ℚ) by linarith)
    omega
  have hfrac_ge_one : 1 ≤ ((p : ℚ) - 3) / (2 * (k : ℚ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hle_rat : (2 : ℚ) * (k : ℚ) + 3 ≤ (p : ℚ) := by
      exact_mod_cast (show 2 * k + 3 ≤ p by omega)
    linarith
  obtain ⟨C, hdim, hdist⟩ :=
    exists_linearCode_prime_leeMinDist_eq (n := k + 1) (k := k) (p := p) (Nat.le_succ k)
  rw [← hdist]
  by_cases hmds : IsMDS C
  · obtain ⟨g, hg_mem, hg_ne, hg_val, hg_norm, hg_diff⟩ :=
      exists_normalized_sysRows_of_isMDS (by omega) hdim hmds
    by_cases hex1 : ∃ r : Fin k, (g r (Fin.last k)).val = 1
    · obtain ⟨r, hr1⟩ := hex1
      have hle2 : Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) ≤ 2 := by
        have hle := Set.leeMinDist_le_leeNorm C.zero_mem (hg_mem r) (hg_ne r)
        rwa [hg_norm r, hr1] at hle
      have hle2' : (Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) : ℚ) ≤ 2 :=
        by exact_mod_cast hle2
      linarith
    · push Not at hex1
      by_cases hinj : Function.Injective (fun r : Fin k ↦ (g r (Fin.last k)).val)
      · by_cases hk1 : k = 1
        · subst hk1
          let r₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
          have hle := Set.leeMinDist_le_leeNorm C.zero_mem (hg_mem r₀) (hg_ne r₀)
          have hnorm_le : Set.leeMinDist (C : Set (Fin 2 → ZMod p)) ≤ 1 + m := by
            have := (hg_val r₀).2; have := hg_norm r₀; omega
          have hnorm_rat : (Set.leeMinDist (C : Set (Fin 2 → ZMod p)) : ℚ) ≤ 1 + (m : ℚ) :=
            by exact_mod_cast hnorm_le
          have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
          linarith
        · have hk2 : 2 ≤ k := by omega
          rw [← Rat.cast_le (K := ℝ)]
          push_cast
          let μ : ℝ := ((p : ℝ) - 3) / 2
          have hμ_pos : 0 < μ := by
            dsimp only [μ]
            have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            linarith
          let φ : Fin k → ℝ := fun r ↦ ((g r (Fin.last k)).val : ℝ) - 1
          have hφ_inj : Function.Injective φ := fun r₁ r₂ heq ↦
            hinj (Nat.cast_injective (R := ℝ) (by dsimp only [φ] at heq; linarith))
          let A : Finset ℝ := Finset.univ.image φ
          have hA_card : A.card = k := by
            rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
          have hA_sub : (A : Set ℝ) ⊆ Set.Ioc 0 μ := by
            intro x hx
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            have hv_ge2 : (2 : ℝ) ≤ ((g r (Fin.last k)).val : ℝ) := by
              exact_mod_cast (show 2 ≤ (g r (Fin.last k)).val by
                have := (hg_val r).1; have := hex1 r; omega)
            have hv_le : ((g r (Fin.last k)).val : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (show (g r (Fin.last k)).val ≤ m by have := (hg_val r).2; omega)
            have hpr : (p : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
            exact ⟨by dsimp only [φ]; linarith, by dsimp only [φ, μ]; linarith⟩
          obtain ⟨x, hxB, hx_pos, hx_le⟩ :=
            exists_mem_union_abs_sub_le_div hk2 hμ_pos hA_sub hA_card
          have hμ_div : μ / (k : ℝ) = ((p : ℝ) - 3) / (2 * (k : ℝ)) := by dsimp only [μ]; ring
          rw [hμ_div] at hx_le
          rcases hxB with hxA | ⟨a, haA, b, hbA, rfl⟩
          · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxA)
            have hle_nat := Set.leeMinDist_le_leeNorm C.zero_mem (hg_mem r) (hg_ne r)
            have hle_real : (Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) : ℝ) ≤
                1 + ((g r (Fin.last k)).val : ℝ) := by
              rw [hg_norm r] at hle_nat; exact_mod_cast hle_nat
            dsimp only [φ] at hx_le; linarith
          · obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp haA
            obtain ⟨r₂, -, rfl⟩ := Finset.mem_image.mp hbA
            have hr_ne : r₁ ≠ r₂ := by rintro rfl; simp at hx_pos
            obtain ⟨hsub_mem, hsub_ne, hsub_norm⟩ := hg_diff r₁ r₂ hr_ne
            have hle_real : (Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) : ℝ) ≤
                (leeNorm (g r₁ - g r₂) : ℝ) :=
              by exact_mod_cast Set.leeMinDist_le_leeNorm C.zero_mem hsub_mem hsub_ne
            have habs_eq : |φ r₁ - φ r₂| =
                |((g r₁ (Fin.last k)).val : ℝ) - ((g r₂ (Fin.last k)).val : ℝ)| := by
              dsimp only [φ]; ring_nf
            linarith
      · rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨r₁, r₂, hval_eq, hr_ne⟩ := hinj
        obtain ⟨hsub_mem, hsub_ne, hsub_norm⟩ := hg_diff r₁ r₂ hr_ne
        rw [hval_eq, sub_self, abs_zero, add_zero] at hsub_norm
        have hle2 : Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) ≤ 2 := by
          have hnorm2 : leeNorm (g r₁ - g r₂) = 2 := by exact_mod_cast hsub_norm
          exact hnorm2 ▸ Set.leeMinDist_le_leeNorm C.zero_mem hsub_mem hsub_ne
        have hle2' : (Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) : ℚ) ≤ 2 :=
          by exact_mod_cast hle2
        linarith
  · have hle1' : (Set.leeMinDist (C : Set (Fin (k + 1) → ZMod p)) : ℚ) ≤ 1 :=
      by exact_mod_cast leeMinDist_le_one_of_finrank_eq_of_not_isMDS hk hdim hmds
    linarith

/-- Ray-averaging upper bound on 1-dimensional codes over `ZMod p` ($p$ prime, $n \ge 1$):
$\Phi(n, 1, p) \le n \mu_p$. -/
theorem mldrMaxLeeMinDist_rank_one_le {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    (mldrMaxLeeMinDist n 1 p 1 : ℚ) ≤ (n : ℚ) * ZMod.avgNonzeroLeeWeight p := by
  have hp : p.Prime := Fact.out
  obtain ⟨C, hdim, hdist⟩ := exists_linearCode_prime_leeMinDist_eq (p := p) hn
  have hC : C ≠ ⊥ := ne_bot_of_pos_finrank (by omega)
  have hray := leeMinDist_le_avgNonzeroLeeWeight_mul_hammingMinDist hC
  have hd_le : ((C : Set (Fin n → ZMod p)).hammingMinDist : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (Set.hammingMinDist_le_card (C := (C : Set (Fin n → ZMod p)))).trans_eq
      (Fintype.card_fin n)
  have hμ_nonneg : 0 ≤ ZMod.avgNonzeroLeeWeight p := (ZMod.avgNonzeroLeeWeight_pos hp.two_le).le
  rw [← hdist, mul_comm]
  exact hray.trans (mul_le_mul_of_nonneg_left hd_le hμ_nonneg)

/-- For an odd prime $p > 2$ and $n \ge 1$, equality $\Phi(n, 1, p) = n \mu_p$ forces
$(p - 1) / 2 \mid n$. -/
theorem half_sub_one_dvd_of_mldrMaxLeeMinDist_rank_one_eq {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn : 1 ≤ n) (heq : (mldrMaxLeeMinDist n 1 p 1 : ℚ) = (n : ℚ) * ZMod.avgNonzeroLeeWeight p) :
    (p - 1) / 2 ∣ n := by
  have hp : p.Prime := Fact.out
  obtain ⟨C, hdim, hdist⟩ := exists_linearCode_prime_leeMinDist_eq (p := p) hn
  have hC : C ≠ ⊥ := ne_bot_of_pos_finrank (by omega)
  have hray := leeMinDist_le_avgNonzeroLeeWeight_mul_hammingMinDist hC
  have hd_le : ((C : Set (Fin n → ZMod p)).hammingMinDist : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (Set.hammingMinDist_le_card (C := (C : Set (Fin n → ZMod p)))).trans_eq
      (Fintype.card_fin n)
  have hμ_pos : 0 < ZMod.avgNonzeroLeeWeight p := ZMod.avgNonzeroLeeWeight_pos hp.two_le
  have hdist_rat : (Set.leeMinDist (C : Set (Fin n → ZMod p)) : ℚ) =
      (n : ℚ) * ZMod.avgNonzeroLeeWeight p := hdist ▸ heq
  have hd_eq_rat : ((C : Set (Fin n → ZMod p)).hammingMinDist : ℚ) = (n : ℚ) := by nlinarith
  have hd_eq : (C : Set (Fin n → ZMod p)).hammingMinDist = n := Nat.cast_injective hd_eq_rat
  have hlee_eq : (Set.leeMinDist (C : Set (Fin n → ZMod p)) : ℚ) =
      ((C : Set (Fin n → ZMod p)).hammingMinDist : ℚ) * ZMod.avgNonzeroLeeWeight p := by
    rw [hd_eq_rat, hdist_rat]
  exact hd_eq ▸ half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq hp hp2 hC hlee_eq

/-- For any prime $p$ and $n \ge 1$, equality $\Phi(n, 1, p) = n \mu_p$ holds only if
$n = \alpha \cdot (p - 1) / 2$ for some positive integer $\alpha$. -/
theorem exists_pos_mul_of_mldrMaxLeeMinDist_rank_one_eq {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (heq : (mldrMaxLeeMinDist n 1 p 1 : ℚ) = (n : ℚ) * ZMod.avgNonzeroLeeWeight p) :
    ∃ α : ℕ, 0 < α ∧ (n : ℚ) = (α : ℚ) * (((p : ℚ) - 1) / 2) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨2 * n, by omega, by push_cast; ring⟩
  · have hgt2 : 2 < p := by have := hp.two_le; omega
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    obtain ⟨α, hα⟩ := half_sub_one_dvd_of_mldrMaxLeeMinDist_rank_one_eq hgt2 hn heq
    have hα_pos : 0 < α := by
      rcases Nat.eq_zero_or_pos α with rfl | hpos
      · omega
      · exact hpos
    refine ⟨α, hα_pos, ?_⟩
    have hm_eq : (p - 1) / 2 = m := by omega
    rw [hm_eq] at hα
    have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
    have hnq : (n : ℚ) = (m : ℚ) * (α : ℚ) := by exact_mod_cast hα
    rw [hnq, hpq]
    ring

/-- Bundled six-part summary of elementary properties of $\Phi(n, k, p)$ for prime $p$. -/
theorem mldrMaxLeeMinDist_prime_properties {p : ℕ} [Fact p.Prime] :
    (∀ k : ℕ, 1 ≤ k → mldrMaxLeeMinDist k k p 1 = 1) ∧
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      mldrMaxLeeMinDist n k p 1 ≤ mldrMaxLeeMinDist (n + 1) k p 1) ∧
    (∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n →
      mldrMaxLeeMinDist n (k + 1) p 1 ≤ mldrMaxLeeMinDist n k p 1) ∧
    (∀ k : ℕ, 1 ≤ k → ((p = 2 ∨ p = 3) ∨ ((p : ℚ) - 1) / 2 ≤ (k : ℚ)) →
      mldrMaxLeeMinDist (k + 1) k p 1 = 2) ∧
    (5 ≤ p → ∀ k : ℕ, 1 ≤ k → (k : ℚ) < ((p : ℚ) - 1) / 2 →
      (mldrMaxLeeMinDist (k + 1) k p 1 : ℚ) ≤ 2 + ((p : ℚ) - 3) / (2 * (k : ℚ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (mldrMaxLeeMinDist n 1 p 1 : ℚ) ≤ (n : ℚ) * ZMod.avgNonzeroLeeWeight p ∧
        ((mldrMaxLeeMinDist n 1 p 1 : ℚ) = (n : ℚ) * ZMod.avgNonzeroLeeWeight p →
          ∃ α : ℕ, 0 < α ∧ (n : ℚ) = (α : ℚ) * (((p : ℚ) - 1) / 2))) :=
  ⟨fun _ hk ↦ mldrMaxLeeMinDist_self_eq_one hk,
   fun _ _ hk hkn ↦ mldrMaxLeeMinDist_le_succ_left hk hkn,
   fun _ _ hk hkn ↦ mldrMaxLeeMinDist_succ_right_le hk hkn,
   fun _ hk h ↦ mldrMaxLeeMinDist_succ_self_eq_two hk h,
   fun hp5 _ hk hkp ↦ mldrMaxLeeMinDist_succ_self_le hp5 hk hkp,
   fun _ hn ↦ ⟨mldrMaxLeeMinDist_rank_one_le hn,
     exists_pos_mul_of_mldrMaxLeeMinDist_rank_one_eq hn⟩⟩

/-! ### 4. Wood Divisibility Obstacle and Short-Code Strict Upper Bound -/

/-- For an odd prime $p > 2$ and a nonzero linear code `C ≤ ι → ZMod p`, attaining the
ray-averaging bound $d_L(C) = d \cdot \mu_p$ forces $(p - 1) / 2 \mid d$, where
$d = \mathrm{hammingMinDist}(C)$. -/
theorem half_sub_one_dvd_of_leeMinDist_eq_mul_avg {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod p) ι} (hC : C ≠ ⊥)
    (heq : (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) =
      ((C : Set (ι → ZMod p)).hammingMinDist : ℚ) * ZMod.avgNonzeroLeeWeight p) :
    (p - 1) / 2 ∣ (C : Set (ι → ZMod p)).hammingMinDist :=
  half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq Fact.out hp2 hC heq

/-- For an odd prime $p > 2$ and a nonzero linear code `C ≤ ι → ZMod p` of minimum Hamming
distance $d$, if $p \equiv 3 \pmod 4$ or $d$ is even and $(p - 1) / 2 \nmid d$, then
$d_L(C) \le d \cdot \mu_p - 1$. -/
theorem leeMinDist_le_hammingMinDist_mul_avg_sub_one {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod p) ι} (hC : C ≠ ⊥)
    (hpar : p % 4 = 3 ∨ Even (C : Set (ι → ZMod p)).hammingMinDist)
    (hndvd : ¬ ((p - 1) / 2 ∣ (C : Set (ι → ZMod p)).hammingMinDist)) :
    (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤
      ((C : Set (ι → ZMod p)).hammingMinDist : ℚ) * ZMod.avgNonzeroLeeWeight p - 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let d := (C : Set (ι → ZMod p)).hammingMinDist
  have hdvd4 : 4 ∣ d * (p + 1) := by
    rcases hpar with hp4 | hd_even
    · exact dvd_mul_of_dvd_right (by omega) d
    · obtain ⟨r, hr⟩ := hd_even
      obtain ⟨s, hs⟩ := hp_odd
      refine ⟨r * (s + 1), ?_⟩
      dsimp only [d]
      rw [hr, hs]
      ring
  obtain ⟨M, hM⟩ := hdvd4
  have hprod_eq : (d : ℚ) * ZMod.avgNonzeroLeeWeight p = (M : ℚ) := by
    rw [ZMod.avgNonzeroLeeWeight_odd hp.two_le hp_odd]
    have hM_rat : (d : ℚ) * ((p : ℚ) + 1) = 4 * (M : ℚ) := by exact_mod_cast hM
    linarith
  have hle_M : Set.leeMinDist (C : Set (ι → ZMod p)) ≤ M := by
    have hray := leeMinDist_le_avgNonzeroLeeWeight_mul_hammingMinDist hC
    rw [mul_comm] at hray
    change (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤
      (d : ℚ) * ZMod.avgNonzeroLeeWeight p at hray
    rw [hprod_eq] at hray
    exact Nat.cast_le.mp hray
  have hne_M : Set.leeMinDist (C : Set (ι → ZMod p)) ≠ M := by
    intro heq
    apply hndvd
    refine half_sub_one_dvd_of_leeMinDist_eq_mul_avg hp2 hC ?_
    change (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) = (d : ℚ) * ZMod.avgNonzeroLeeWeight p
    rw [hprod_eq, heq]
  have hlt_M' : (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) + 1 ≤ (M : ℚ) := by
    exact_mod_cast (show Set.leeMinDist (C : Set (ι → ZMod p)) + 1 ≤ M by omega)
  change (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤ (d : ℚ) * ZMod.avgNonzeroLeeWeight p - 1
  linarith

/-- Short-code strict upper bound: for prime $p$, $1 \le k \le n$, and $n \le k + (p - 5) / 2$,
$\Phi(n, k, p) < \mu_p (n - k + 1)$. -/
theorem mldrMaxLeeMinDist_lt_avgNonzeroLeeWeight_mul {n k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hkn : k ≤ n) (hlen : (n : ℚ) ≤ (k : ℚ) + ((p : ℚ) - 5) / 2) :
    (mldrMaxLeeMinDist n k p 1 : ℚ) < ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (k : ℚ) + 1) := by
  have hp : p.Prime := Fact.out
  have hkn_rat : (k : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hkn
  have hp5 : 5 ≤ p := Nat.cast_le.mp (show (5 : ℚ) ≤ (p : ℚ) by linarith)
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨C, hdim, hdist⟩ := exists_linearCode_prime_leeMinDist_eq (p := p) hkn
  have hC : C ≠ ⊥ := ne_bot_of_pos_finrank (by omega)
  let d := (C : Set (Fin n → ZMod p)).hammingMinDist
  have hd_pos : 1 ≤ d :=
    Nat.succ_le_of_lt (Set.hammingMinDist_pos_iff.mpr (nontrivial_coe_of_ne_bot hC))
  have hd_sing : d ≤ n - k + 1 := by
    have hsing := finrank_add_hammingMinDist_le_card_add_one hC
    rw [Fintype.card_fin, hdim] at hsing; omega
  have hμ_pos : 0 < ZMod.avgNonzeroLeeWeight p := ZMod.avgNonzeroLeeWeight_pos hp.two_le
  have hray : (Set.leeMinDist (C : Set (Fin n → ZMod p)) : ℚ) ≤
      ZMod.avgNonzeroLeeWeight p * (d : ℚ) :=
    leeMinDist_le_avgNonzeroLeeWeight_mul_hammingMinDist hC
  rw [← hdist]
  by_cases hd_lt : d ≤ n - k
  · have hd_lt_rat : (d : ℚ) < (n : ℚ) - (k : ℚ) + 1 := by
      have hd_le_rat : (d : ℚ) ≤ ((n - k : ℕ) : ℚ) := Nat.cast_le.mpr hd_lt
      rw [Nat.cast_sub hkn] at hd_le_rat; linarith
    exact hray.trans_lt (mul_lt_mul_of_pos_left hd_lt_rat hμ_pos)
  · have hd_eq : d = n - k + 1 := by omega
    have hd_rat : (d : ℚ) = (n : ℚ) - (k : ℚ) + 1 := by
      rw [hd_eq, Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
    have hd_lt_half : d < (p - 1) / 2 := by
      have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
      have hlt_m : d < m := Nat.cast_lt.mp (show (d : ℚ) < (m : ℚ) by linarith)
      omega
    have hndvd : ¬ ((p - 1) / 2 ∣ d) := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt_half
    have hne : (Set.leeMinDist (C : Set (Fin n → ZMod p)) : ℚ) ≠
        ZMod.avgNonzeroLeeWeight p * (d : ℚ) := fun heq ↦
      hndvd (half_sub_one_dvd_of_leeMinDist_eq_mul_avg (by omega) hC
        (show (Set.leeMinDist (C : Set (Fin n → ZMod p)) : ℚ) =
          (d : ℚ) * ZMod.avgNonzeroLeeWeight p by linarith))
    rw [← hd_rat]
    exact lt_of_le_of_ne hray hne

end Papers.arxiv_2408_11107
