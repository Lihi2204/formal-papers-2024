module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2410_14473.NormalizedDistance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Visible Polytopes in Cyclotomic Hypercubes

This module formalizes mutual visibility of lattice points in the symmetric cyclotomic hypercube
$\mathscr{B}(p, N)$, its characterization via coordinate-difference greatest common divisors,
self-visible $K$-polytopes $\Omega_K(p, N)$, and the positive proportion and nonemptiness of
$\Omega_K(p, N)$ inside $\mathscr{B}(p, N)^K$ for all sufficiently large primes $p$ and all
$N \ge 1$.

## Main declarations

- `Papers.«arxiv-2410.14473».IsVisible`,
  `Papers.«arxiv-2410.14473».isVisible_def`,
  `Papers.«arxiv-2410.14473».isVisible_symm`,
  `Papers.«arxiv-2410.14473».isVisible_iff_gcd_eq_one`: mutual visibility of points in
  $\mathscr{B}(p, N)$ and its characterization via the greatest common divisor of coordinate
  differences.
- `Papers.«arxiv-2410.14473».IsSelfVisible`,
  `Papers.«arxiv-2410.14473».isSelfVisible_def`,
  `Papers.«arxiv-2410.14473».isSelfVisible_iff_ne`: pairwise mutual visibility of a $K$-tuple of
  vertices in $\mathscr{B}(p, N)$.
- `Papers.«arxiv-2410.14473».selfVisiblePolytopes`,
  `Papers.«arxiv-2410.14473».selfVisiblePolytopes_def`,
  `Papers.«arxiv-2410.14473».mem_selfVisiblePolytopes_iff`: the finite set $\Omega_K(p, N)$ of
  self-visible $K$-polytopes with vertices in $\mathscr{B}(p, N)$.
- `Papers.«arxiv-2410.14473».selfVisiblePolytopes_density_ge`,
  `Papers.«arxiv-2410.14473».selfVisiblePolytopes_nonempty`: lower density bound
  $\#\Omega_K(p, N) \ge (\#\mathscr{B}(p, N))^K / 2$ and nonemptiness for all sufficiently large
  primes $p$ and all $N \ge 1$.

## Source correspondence

Formalizes the definitions of mutual visibility, self-visible $K$-polytopes, the set
$\Omega_K(p, N)$, and the positive-density property of $\Omega_K(p, N)$ in $\mathscr{B}(p, N)^K$
from Subsection 1.2 ("Pyramids with leveled heights") of `arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Visibility and self-visible polytopes -/

/-- Two points $\alpha, \beta \in \mathscr{B}(p, N)$ are *visible* from each other if
$\alpha \ne \beta$ and no point $\gamma \in \mathscr{B}(p, N)$ distinct from $\alpha$ and $\beta$
lies strictly on the $\omega$-coordinate line segment joining $\alpha$ and $\beta$. -/
def IsVisible {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) : Prop :=
  α ∈ cyclotomicBox p N ∧ β ∈ cyclotomicBox p N ∧ α ≠ β ∧
    ¬ ∃ γ ∈ cyclotomicBox p N, γ ≠ α ∧ γ ≠ β ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        ∀ j : Fin (p - 1), (coords hp γ j : ℝ) =
          (1 - t) * (coords hp α j : ℝ) + t * (coords hp β j : ℝ)

/-- Definitional unfolding lemma for `IsVisible`. -/
theorem isVisible_def {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) :
    IsVisible hp N α β =
      (α ∈ cyclotomicBox p N ∧ β ∈ cyclotomicBox p N ∧ α ≠ β ∧
        ¬ ∃ γ ∈ cyclotomicBox p N, γ ≠ α ∧ γ ≠ β ∧
          ∃ t : ℝ, 0 < t ∧ t < 1 ∧
            ∀ j : Fin (p - 1), (coords hp γ j : ℝ) =
              (1 - t) * (coords hp α j : ℝ) + t * (coords hp β j : ℝ)) := by rfl

/-- Mutual visibility is symmetric. -/
theorem isVisible_symm {p : ℕ} (hp : p.Prime) (N : ℕ) {α β : cyclotomicSubfield p}
    (h : IsVisible hp N α β) : IsVisible hp N β α := by
  rcases h with ⟨hα, hβ, hne, hnot⟩
  refine ⟨hβ, hα, hne.symm, ?_⟩
  rintro ⟨γ, hγ, hγα, hγβ, t, ht0, ht1, hline⟩
  refine hnot ⟨γ, hγ, hγβ, hγα, 1 - t, by linarith, by linarith, fun j ↦ ?_⟩
  have hj := hline j
  linarith

private lemma boxCoords_mem_iff_Icc {p N : ℕ} (a : Fin (p - 1) → ℤ) :
    a ∈ boxCoords p N ↔ ∀ j : Fin (p - 1), -(N : ℤ) ≤ a j ∧ a j ≤ (N : ℤ) := by
  rw [boxCoords_def, Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ Finset.mem_Icc

/-- Two box elements `fromIntCoords p a` and `fromIntCoords p b` with `a, b ∈ boxCoords p N` are
mutually visible if and only if the greatest common divisor of `|b j - a j|` over
`j : Fin (p - 1)` equals `1`. -/
theorem isVisible_iff_gcd_eq_one {p : ℕ} (hp : p.Prime) {N : ℕ} {a b : Fin (p - 1) → ℤ}
    (ha : a ∈ boxCoords p N) (hb : b ∈ boxCoords p N) :
    IsVisible hp N (fromIntCoords p a) (fromIntCoords p b) ↔
      Finset.univ.gcd (fun j : Fin (p - 1) ↦ (b j - a j).natAbs) = 1 := by
  have ha_mem : fromIntCoords p a ∈ cyclotomicBox p N :=
    (mem_cyclotomicBox_iff p N _).mpr ⟨a, (boxCoords_mem_iff_Icc a).mp ha, rfl⟩
  have hb_mem : fromIntCoords p b ∈ cyclotomicBox p N :=
    (mem_cyclotomicBox_iff p N _).mpr ⟨b, (boxCoords_mem_iff_Icc b).mp hb, rfl⟩
  have hj0 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set g : ℕ := Finset.univ.gcd (fun j : Fin (p - 1) ↦ (b j - a j).natAbs)
  constructor
  · rintro ⟨_, _, hne, hnot⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg (fromIntCoords p) h)
    have hne_coord : ∃ j₀ : Fin (p - 1), a j₀ ≠ b j₀ := by
      by_contra h
      push Not at h
      exact hab (funext h)
    rcases hne_coord with ⟨j₀, hj₀⟩
    have hg0 : g ≠ 0 := by
      intro hg
      have hall := Finset.gcd_eq_zero_iff.mp hg
      have := hall j₀ (Finset.mem_univ j₀)
      omega
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    let c : Fin (p - 1) → ℤ := fun j ↦ a j + (b j - a j) / (g : ℤ)
    have hc_div : ∀ j : Fin (p - 1), (g : ℤ) ∣ b j - a j := fun j ↦ by
      have hdvd : g ∣ (b j - a j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      exact Int.natCast_dvd.mpr hdvd
    have hc_mul : ∀ j : Fin (p - 1), (g : ℤ) * (c j - a j) = b j - a j := fun j ↦ by
      dsimp only [c]
      rw [add_sub_cancel_left]
      exact Int.mul_ediv_cancel' (hc_div j)
    let t : ℝ := 1 / (g : ℝ)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      dsimp only [t]
      rw [div_lt_one hg_pos]
      exact_mod_cast (by omega : 1 < g)
    have hline : ∀ j : Fin (p - 1), (coords hp (fromIntCoords p c) j : ℝ) =
        (1 - t) * (coords hp (fromIntCoords p a) j : ℝ) +
          t * (coords hp (fromIntCoords p b) j : ℝ) := fun j ↦ by
      simp only [coords_fromIntCoords hp]
      have hmulR : (g : ℝ) * ((c j : ℝ) - (a j : ℝ)) = (b j : ℝ) - (a j : ℝ) := by
        exact_mod_cast hc_mul j
      have hdiv : (c j : ℝ) - (a j : ℝ) = t * ((b j : ℝ) - (a j : ℝ)) := by
        dsimp only [t]
        field_simp [hg_pos.ne']
        linarith
      have hR' : (c j : ℝ) = (1 - t) * (a j : ℝ) + t * (b j : ℝ) := by linarith
      simpa only [coords_fromIntCoords hp, Rat.cast_intCast] using hR'
    have hc_box : c ∈ boxCoords p N := by
      rw [boxCoords_mem_iff_Icc]
      have haI := (boxCoords_mem_iff_Icc a).mp ha
      have hbI := (boxCoords_mem_iff_Icc b).mp hb
      intro j
      have hR := hline j
      simp only [coords_fromIntCoords hp, Rat.cast_intCast] at hR
      have haR : -(N : ℝ) ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ (N : ℝ) := by exact_mod_cast haI j
      have hbR : -(N : ℝ) ≤ (b j : ℝ) ∧ (b j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbI j
      have h1t : 0 ≤ 1 - t := by linarith
      have ht0' : 0 ≤ t := ht0.le
      have hc_lo : (1 - t) * (-(N : ℝ)) + t * (-(N : ℝ)) ≤ (c j : ℝ) := by
        rw [hR]
        exact add_le_add (mul_le_mul_of_nonneg_left haR.1 h1t)
          (mul_le_mul_of_nonneg_left hbR.1 ht0')
      have hc_hi : (c j : ℝ) ≤ (1 - t) * (N : ℝ) + t * (N : ℝ) := by
        rw [hR]
        exact add_le_add (mul_le_mul_of_nonneg_left haR.2 h1t)
          (mul_le_mul_of_nonneg_left hbR.2 ht0')
      have hlo : -(N : ℝ) ≤ (c j : ℝ) := by linarith
      have hhi : (c j : ℝ) ≤ (N : ℝ) := by linarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hγ_mem : fromIntCoords p c ∈ cyclotomicBox p N :=
      (mem_cyclotomicBox_iff p N _).mpr ⟨c, (boxCoords_mem_iff_Icc c).mp hc_box, rfl⟩
    have hγa : fromIntCoords p c ≠ fromIntCoords p a := by
      intro hca
      have hc_eq := fromIntCoords_injective hp hca
      have hc0 : c j₀ - a j₀ = 0 := by rw [hc_eq, sub_self]
      have h0 := hc_mul j₀
      rw [hc0, mul_zero] at h0
      exact hj₀ (by omega)
    have hγb : fromIntCoords p c ≠ fromIntCoords p b := by
      intro hcb
      have hc_eq := fromIntCoords_injective hp hcb
      have hcR : (c j₀ : ℝ) = (b j₀ : ℝ) := by exact_mod_cast congrFun hc_eq j₀
      have hR := hline j₀
      simp only [coords_fromIntCoords hp, Rat.cast_intCast] at hR
      have hzero : (1 - t) * ((b j₀ : ℝ) - (a j₀ : ℝ)) = 0 := by
        calc (1 - t) * ((b j₀ : ℝ) - (a j₀ : ℝ))
            = (b j₀ : ℝ) - ((1 - t) * (a j₀ : ℝ) + t * (b j₀ : ℝ)) := by ring
          _ = (b j₀ : ℝ) - (c j₀ : ℝ) := by rw [← hR]
          _ = 0 := by rw [hcR, sub_self]
      rcases mul_eq_zero.mp hzero with h1t | hba
      · linarith
      · have : (b j₀ : ℝ) = (a j₀ : ℝ) := sub_eq_zero.mp hba
        exact hj₀ (by exact_mod_cast this.symm)
    exact hnot ⟨fromIntCoords p c, hγ_mem, hγa, hγb, t, ht0, ht1, hline⟩
  · intro hg1
    have hab : a ≠ b := by
      intro h
      subst h
      have hg0 : g = 0 := Finset.gcd_eq_zero_iff.mpr fun j _ ↦ by simp
      omega
    refine ⟨ha_mem, hb_mem, fun h ↦ hab (fromIntCoords_injective hp h), ?_⟩
    rintro ⟨γ, hγ_mem, hγα, hγβ, t, ht0, ht1, hline⟩
    obtain ⟨c, _, rfl⟩ := (mem_cyclotomicBox_iff p N γ).mp hγ_mem
    have hne_coord : ∃ j₀ : Fin (p - 1), a j₀ ≠ b j₀ := by
      by_contra h
      push Not at h
      exact hab (funext h)
    rcases hne_coord with ⟨j₀, hj₀⟩
    let q : ℚ := (c j₀ - a j₀ : ℚ) / (b j₀ - a j₀ : ℚ)
    have ht_eq : t = (q : ℝ) := by
      have h0 := hline j₀
      simp only [coords_fromIntCoords hp, Rat.cast_intCast] at h0
      have hbaR : ((b j₀ : ℝ) - (a j₀ : ℝ)) ≠ 0 := by
        intro h
        exact hj₀ (by exact_mod_cast (sub_eq_zero.mp h).symm)
      have hqR : (q : ℝ) = ((c j₀ : ℝ) - (a j₀ : ℝ)) / ((b j₀ : ℝ) - (a j₀ : ℝ)) := by
        dsimp only [q]; push_cast; rfl
      rw [hqR]
      refine (eq_div_iff hbaR).mpr ?_
      calc t * ((b j₀ : ℝ) - (a j₀ : ℝ))
          = ((1 - t) * (a j₀ : ℝ) + t * (b j₀ : ℝ)) - (a j₀ : ℝ) := by ring
        _ = (c j₀ : ℝ) - (a j₀ : ℝ) := by rw [← h0]
    have hq0 : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := ht_eq ▸ ht0
      exact_mod_cast this
    have hq1 : q < 1 := by
      have : (q : ℝ) < 1 := ht_eq ▸ ht1
      exact_mod_cast this
    have hden_gt : 1 < q.den := by
      by_contra hle
      have hden1 : q.den = 1 := by
        have := q.pos
        omega
      have hq_int : q = (q.num : ℚ) := by
        rw [← q.num_div_den, hden1]
        simp
      rw [hq_int] at hq0 hq1
      have hnum0 : (0 : ℤ) < q.num := by exact_mod_cast hq0
      have hnum1 : q.num < 1 := by exact_mod_cast hq1
      omega
    have hdiv_all : ∀ j : Fin (p - 1), q.den ∣ (b j - a j).natAbs := fun j ↦ by
      have hjR := hline j
      simp only [coords_fromIntCoords hp, ht_eq, Rat.cast_intCast] at hjR
      have hjQ : (c j : ℚ) = (1 - q) * (a j : ℚ) + q * (b j : ℚ) := by
        exact_mod_cast hjR
      have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by
        have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        have hnd : (q.num : ℚ) / (q.den : ℚ) = q := by
          simpa using q.num_div_den
        exact (div_eq_iff hd0).mp hnd
      have hmulQ : ((q.den : ℤ) * (c j - a j) : ℚ) = ((q.num * (b j - a j) : ℤ) : ℚ) := by
        push_cast
        calc (q.den : ℚ) * ((c j : ℚ) - (a j : ℚ))
            = (q.den : ℚ) * (((1 - q) * (a j : ℚ) + q * (b j : ℚ)) - (a j : ℚ)) := by rw [hjQ]
          _ = (q * (q.den : ℚ)) * ((b j : ℚ) - (a j : ℚ)) := by ring
          _ = (q.num : ℚ) * ((b j : ℚ) - (a j : ℚ)) := by rw [← hq_eq]
      have hmulZ : (q.den : ℤ) * (c j - a j) = q.num * (b j - a j) := by
        exact_mod_cast hmulQ
      have hdvdZ : (q.den : ℤ) ∣ q.num * (b j - a j) := ⟨c j - a j, hmulZ.symm⟩
      have hdvdN : q.den ∣ q.num.natAbs * (b j - a j).natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvdZ
      exact q.reduced.symm.dvd_of_dvd_mul_left hdvdN
    have hdvd_g : q.den ∣ g := Finset.dvd_gcd fun j _ ↦ hdiv_all j
    rw [hg1] at hdvd_g
    have : q.den = 1 := Nat.dvd_one.mp hdvd_g
    omega

/-- A $K$-tuple `α : Fin K → cyclotomicSubfield p` is *self-visible* if every pair of vertices
`α j` and `α k` with `j < k` is mutually visible. -/
def IsSelfVisible {p : ℕ} (hp : p.Prime) (N K : ℕ) (α : Fin K → cyclotomicSubfield p) : Prop :=
  ∀ j k : Fin K, j < k → IsVisible hp N (α j) (α k)

/-- Definitional unfolding lemma for `IsSelfVisible`. -/
theorem isSelfVisible_def {p : ℕ} (hp : p.Prime) (N K : ℕ)
    (α : Fin K → cyclotomicSubfield p) :
    IsSelfVisible hp N K α = (∀ j k : Fin K, j < k → IsVisible hp N (α j) (α k)) := by rfl

/-- A $K$-tuple is self-visible if and only if every pair of distinct indices `j ≠ k` corresponds
to mutually visible vertices. -/
theorem isSelfVisible_iff_ne {p : ℕ} (hp : p.Prime) (N K : ℕ)
    (α : Fin K → cyclotomicSubfield p) :
    IsSelfVisible hp N K α ↔ ∀ j k : Fin K, j ≠ k → IsVisible hp N (α j) (α k) := by
  constructor
  · intro h j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact h j k hlt
    · exact isVisible_symm hp N (h k j hgt)
  · intro h j k hjk
    exact h j k hjk.ne

/-- The finite set $\Omega_K(p, N)$ of all self-visible $K$-polytopes with vertices in
$\mathscr{B}(p, N)$. -/
noncomputable def selfVisiblePolytopes {p : ℕ} (hp : p.Prime) (N K : ℕ) :
    Finset (Fin K → cyclotomicSubfield p) :=
  @Finset.filter _ (fun α ↦ IsSelfVisible hp N K α) (Classical.decPred _)
    (Fintype.piFinset fun _ : Fin K ↦ cyclotomicBox p N)

/-- Definitional unfolding lemma for `selfVisiblePolytopes`. -/
theorem selfVisiblePolytopes_def {p : ℕ} (hp : p.Prime) (N K : ℕ) :
    selfVisiblePolytopes hp N K =
      @Finset.filter _ (fun α ↦ IsSelfVisible hp N K α) (Classical.decPred _)
        (Fintype.piFinset fun _ : Fin K ↦ cyclotomicBox p N) := by rfl

/-- Membership characterization for `selfVisiblePolytopes`. -/
@[simp]
theorem mem_selfVisiblePolytopes_iff {p : ℕ} (hp : p.Prime) (N K : ℕ)
    (α : Fin K → cyclotomicSubfield p) :
    α ∈ selfVisiblePolytopes hp N K ↔
      (∀ j : Fin K, α j ∈ cyclotomicBox p N) ∧ IsSelfVisible hp N K α := by
  classical
  simp [selfVisiblePolytopes_def, Fintype.mem_piFinset]

/-! ### Elementary density bound for $\Omega_K(p, N)$ -/

private def boxInterval (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma card_filter_mod_eq (M q r : ℕ) (hq : 0 < q) (hr : r < q) :
    ((Finset.range M).filter (fun k ↦ k % q = r)).card =
      if r < M % q then M / q + 1 else M / q := by
  have hdiv : q * (M / q) + M % q = M := Nat.div_add_mod M q
  have hltq : M % q < q := Nat.mod_lt M hq
  split_ifs with hrt
  · rw [← Finset.card_range (M / q + 1)]
    refine (Finset.card_nbij' (fun j ↦ q * j + r) (fun k ↦ k / q) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hqm : q * j ≤ q * (M / q) := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp hj)
      exact ⟨by dsimp only; omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      have hqm : q * (M / q + 1) ≤ q * (k / q) := Nat.mul_le_mul_left q hge
      have hkmod : q * (k / q) + k % q = k := Nat.div_add_mod k q
      rw [Nat.mul_add, mul_one] at hqm
      omega
    · intro j _
      dsimp only
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr, add_zero]
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      dsimp only
      rw [← hk.2, Nat.div_add_mod]
  · rw [← Finset.card_range (M / q)]
    refine (Finset.card_nbij' (fun j ↦ q * j + r) (fun k ↦ k / q) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hqm : q * (j + 1) ≤ q * (M / q) := Nat.mul_le_mul_left q hj
      rw [Nat.mul_add, mul_one] at hqm
      exact ⟨by dsimp only; omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      have hqm : q * (M / q) ≤ q * (k / q) := Nat.mul_le_mul_left q hge
      have hkmod : q * (k / q) + k % q = k := Nat.div_add_mod k q
      omega
    · intro j _
      dsimp only
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr, add_zero]
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      dsimp only
      rw [← hk.2, Nat.div_add_mod]

private lemma sum_sq_card_filter_mod (M q : ℕ) (hq : 0 < q) :
    q * ∑ r ∈ Finset.range q,
        (((Finset.range M).filter (fun k ↦ k % q = r)).card) ^ 2 =
      M ^ 2 + (M % q) * (q - M % q) := by
  set t := M % q
  set s := M / q
  have htq : t < q := Nat.mod_lt M hq
  set u := q - t
  have hqtu : q = t + u := (Nat.add_sub_of_le htq.le).symm
  have hdiv : M = (t + u) * s + t := by rw [← hqtu, Nat.div_add_mod]
  have h1 : ∑ r ∈ Finset.range t,
      (((Finset.range M).filter (fun k ↦ k % q = r)).card) ^ 2 = t * (s + 1) ^ 2 := by
    have hterm : ∀ r ∈ Finset.range t,
        (((Finset.range M).filter (fun k ↦ k % q = r)).card) ^ 2 = (s + 1) ^ 2 := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [card_filter_mod_eq M q r hq (lt_trans hr htq)]
      split_ifs with hrt
      · rfl
      · omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ∑ r ∈ Finset.range u,
      (((Finset.range M).filter (fun k ↦ k % q = t + r)).card) ^ 2 = u * s ^ 2 := by
    have hterm : ∀ r ∈ Finset.range u,
        (((Finset.range M).filter (fun k ↦ k % q = t + r)).card) ^ 2 = s ^ 2 := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [card_filter_mod_eq M q (t + r) hq (by omega)]
      split_ifs with hrt
      · omega
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum : ∑ r ∈ Finset.range q,
      (((Finset.range M).filter (fun k ↦ k % q = r)).card) ^ 2 = t * (s + 1) ^ 2 + u * s ^ 2 := by
    conv_lhs => rw [hqtu, Finset.sum_range_add]
    simp_rw [← hqtu]
    rw [h1, h2]
  rw [hsum, hqtu, hdiv]
  ring

private noncomputable def eqModPairs (N q : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (boxInterval N ×ˢ boxInterval N).filter (fun xy ↦ xy.1 % (q : ℤ) = xy.2 % (q : ℤ))

private lemma card_eqModPairs_eq (N q : ℕ) (hq : 0 < q) :
    (eqModPairs N q).card =
      ∑ r ∈ Finset.range q,
        (((Finset.range (2 * N + 1)).filter (fun k ↦ k % q = r)).card) ^ 2 := by
  classical
  set M := 2 * N + 1
  have h1 : (eqModPairs N q).card =
      ((Finset.range M ×ˢ Finset.range M).filter (fun xy ↦ xy.1 % q = xy.2 % q)).card := by
    refine (Finset.card_nbij'
      (fun xy : ℕ × ℕ ↦ ((xy.1 : ℤ) - (N : ℤ), (xy.2 : ℤ) - (N : ℤ)))
      (fun zw : ℤ × ℤ ↦ ((zw.1 + (N : ℤ)).toNat, (zw.2 + (N : ℤ)).toNat))
      ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hxy
      rw [Finset.mem_coe, eqModPairs, Finset.mem_filter, Finset.mem_product, boxInterval,
        Finset.mem_Icc, Finset.mem_Icc]
      have hmod : (q : ℤ) ∣ ((xy.2 : ℤ) - (N : ℤ)) - ((xy.1 : ℤ) - (N : ℤ)) := by
        rw [show ((xy.2 : ℤ) - (N : ℤ)) - ((xy.1 : ℤ) - (N : ℤ)) = (xy.2 : ℤ) - (xy.1 : ℤ) by
          ring]
        exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hxy.2)
      dsimp only
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, Int.modEq_iff_dvd.mpr hmod⟩
    · intro zw hzw
      rw [Finset.mem_coe, eqModPairs, Finset.mem_filter, Finset.mem_product, boxInterval,
        Finset.mem_Icc, Finset.mem_Icc] at hzw
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      have hmodZ :
          ((zw.1 + (N : ℤ)).toNat : ℤ) ≡ ((zw.2 + (N : ℤ)).toNat : ℤ) [ZMOD (q : ℤ)] := by
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.modEq_iff_dvd]
        have hdvd := Int.modEq_iff_dvd.mp hzw.2
        rwa [show (zw.2 + (N : ℤ)) - (zw.1 + (N : ℤ)) = zw.2 - zw.1 by ring]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, Int.natCast_modEq_iff.mp hmodZ⟩
    · intro xy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hxy
      ext <;> dsimp only <;> omega
    · intro zw hzw
      rw [Finset.mem_coe, eqModPairs, Finset.mem_filter, Finset.mem_product, boxInterval,
        Finset.mem_Icc, Finset.mem_Icc] at hzw
      ext <;> dsimp only <;> omega
  rw [h1]
  let C : ℕ → Finset ℕ := fun r ↦ (Finset.range M).filter (fun k ↦ k % q = r)
  have hunion : (Finset.range M ×ˢ Finset.range M).filter (fun xy ↦ xy.1 % q = xy.2 % q) =
      (Finset.range q).biUnion (fun r ↦ C r ×ˢ C r) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range, C]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩; exact ⟨x % q, Nat.mod_lt x hq, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨r, _, ⟨hx, hxr⟩, ⟨hy, hyr⟩⟩; exact ⟨⟨hx, hy⟩, hxr.trans hyr.symm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ) (fun r ↦ C r ×ˢ C r) := by
    intro r₁ _ r₂ _ hrne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, C] at h1 h2
    exact hrne (h1.1.2.symm.trans h2.1.2)
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.card_product, sq]

private lemma eqModPairs_mul_card (N q : ℕ) (hq : 0 < q) :
    q * (eqModPairs N q).card =
      (2 * N + 1) ^ 2 + ((2 * N + 1) % q) * (q - (2 * N + 1) % q) := by
  rw [card_eqModPairs_eq N q hq, sum_sq_card_filter_mod (2 * N + 1) q hq]

private lemma eqModPairs_ratio_two {N : ℕ} (hN : 1 ≤ N) :
    ((eqModPairs N 2).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ 2 ≤ 5 / 9 := by
  have hM : 3 ≤ 2 * N + 1 := by omega
  have heq := eqModPairs_mul_card N 2 (by omega)
  have hmod : (2 * N + 1) % 2 = 1 := by omega
  rw [hmod] at heq
  have heqR : 2 * ((eqModPairs N 2).card : ℝ) = ((2 * N + 1 : ℕ) : ℝ) ^ 2 + 1 := by
    exact_mod_cast heq
  have hMR : (3 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hM
  have hM2 : (9 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma eqModPairs_ratio_three {N : ℕ} (hN : 1 ≤ N) :
    ((eqModPairs N 3).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ 2 ≤ 5 / 12 := by
  have hM : 3 ≤ 2 * N + 1 := by omega
  have heq := eqModPairs_mul_card N 3 (by omega)
  have hmod : ((2 * N + 1) % 3) * (3 - (2 * N + 1) % 3) ≤ 2 := by
    have hlt : (2 * N + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    interval_cases ((2 * N + 1) % 3) <;> omega
  have hle : 3 * ((eqModPairs N 3).card : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ 2 + 2 := by
    exact_mod_cast heq.le.trans (Nat.add_le_add_left hmod _)
  have hMR : (3 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hM
  have hM2 : (9 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma eqModPairs_ratio_ge_four {N q : ℕ} (hN : 1 ≤ N) (hq4 : 4 ≤ q) (hqN : q ≤ 2 * N) :
    ((eqModPairs N q).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ 2 ≤ 5 / (4 * (q : ℝ)) := by
  have hq0 : 0 < q := by omega
  have heq := eqModPairs_mul_card N q hq0
  have htq : (2 * N + 1) % q ≤ q := (Nat.mod_lt _ hq0).le
  have hqM : q ≤ 2 * N + 1 := by omega
  have hrem : 4 * (((2 * N + 1) % q : ℕ) : ℝ) * (((q - (2 * N + 1) % q : ℕ) : ℝ)) ≤
      (q : ℝ) ^ 2 := by
    have hsum :
        (((2 * N + 1) % q : ℕ) : ℝ) + (((q - (2 * N + 1) % q : ℕ) : ℝ)) = (q : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le htq
    nlinarith [sq_nonneg
      ((((2 * N + 1) % q : ℕ) : ℝ) - (((q - (2 * N + 1) % q : ℕ) : ℝ)))]
  have heqR : (q : ℝ) * ((eqModPairs N q).card : ℝ) =
      ((2 * N + 1 : ℕ) : ℝ) ^ 2 +
        (((2 * N + 1) % q : ℕ) : ℝ) * (((q - (2 * N + 1) % q : ℕ) : ℝ)) := by
    exact_mod_cast heq
  have hbound : 4 * (q : ℝ) * ((eqModPairs N q).card : ℝ) ≤
      4 * ((2 * N + 1 : ℕ) : ℝ) ^ 2 + (q : ℝ) ^ 2 := by linarith
  have hqMR : (q : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hqM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq2M2 : (q : ℝ) ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hMpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hMpos (by positivity)]
  nlinarith

private lemma sum_Icc_telescope (m n : ℕ) (hm : 2 ≤ m) :
    ∑ q ∈ Finset.Icc m n, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
      if m ≤ n then 1 / ((m : ℝ) - 1) - 1 / (n : ℝ) else 0 := by
  induction n with
  | zero =>
    split_ifs with hmn
    · omega
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ n ih =>
    by_cases hlt : n + 1 < m
    · split_ifs with hmn
      · omega
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    · by_cases heq : m = n + 1
      · subst heq
        simp only [le_refl, ite_true, Finset.Icc_self, Finset.sum_singleton]
      · have hmn : m ≤ n := by omega
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        split_ifs
        · push_cast; ring
        · omega

private lemma pair_not_visible_cases {p N : ℕ} (hp : p.Prime) {a b : Fin (p - 1) → ℤ}
    (ha : a ∈ boxCoords p N) (hb : b ∈ boxCoords p N)
    (hnot : ¬ IsVisible hp N (fromIntCoords p a) (fromIntCoords p b)) :
    a = b ∨ ∃ q ∈ Finset.Icc 2 (2 * N), ∀ j : Fin (p - 1), (q : ℤ) ∣ b j - a j := by
  rw [isVisible_iff_gcd_eq_one hp ha hb] at hnot
  set g := Finset.univ.gcd (fun j : Fin (p - 1) ↦ (b j - a j).natAbs)
  by_cases hg0 : g = 0
  · left; ext j
    have hj := Finset.gcd_eq_zero_iff.mp hg0 j (Finset.mem_univ j)
    omega
  · right
    let q := g.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hnot
    have hq_dvd : q ∣ g := Nat.minFac_dvd g
    have hne_coord : ∃ j₀ : Fin (p - 1), (b j₀ - a j₀).natAbs ≠ 0 := by
      by_contra h; push Not at h
      exact hg0 (Finset.gcd_eq_zero_iff.mpr fun j _ ↦ h j)
    rcases hne_coord with ⟨j₀, hj₀⟩
    have hle_j₀ : g ≤ (b j₀ - a j₀).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hj₀) (Finset.gcd_dvd (Finset.mem_univ j₀))
    have haI := (boxCoords_mem_iff_Icc a).mp ha j₀
    have hbI := (boxCoords_mem_iff_Icc b).mp hb j₀
    have hab_le : (b j₀ - a j₀).natAbs ≤ 2 * N := by omega
    have hqg : q ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hq_dvd
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq_prime.two_le, by omega⟩, fun j ↦ ?_⟩
    exact Int.natCast_dvd.mpr (hq_dvd.trans (Finset.gcd_dvd (Finset.mem_univ j)))

private lemma card_filter_all_dvd_le {p N q : ℕ}
    [DecidablePred (fun ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ) ↦
      ∀ j : Fin (p - 1), (q : ℤ) ∣ ab.2 j - ab.1 j)] :
    ((boxCoords p N ×ˢ boxCoords p N).filter
      (fun ab ↦ ∀ j : Fin (p - 1), (q : ℤ) ∣ ab.2 j - ab.1 j)).card =
      (eqModPairs N q).card ^ (p - 1) := by
  classical
  have hbij :
      ((boxCoords p N ×ˢ boxCoords p N).filter
          (fun ab ↦ ∀ j : Fin (p - 1), (q : ℤ) ∣ ab.2 j - ab.1 j)).card =
        (Fintype.piFinset fun _ : Fin (p - 1) ↦ eqModPairs N q).card := by
    refine Finset.card_nbij'
      (fun ab j ↦ (ab.1 j, ab.2 j))
      (fun c ↦ (fun j ↦ (c j).1, fun j ↦ (c j).2)) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boxCoords_def,
        Fintype.mem_piFinset, Fintype.mem_piFinset] at hab
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      rw [eqModPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hab.1.1 j, hab.1.2 j⟩, Int.modEq_iff_dvd.mpr (hab.2 j)⟩
    · intro c hc
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hc
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boxCoords_def,
        Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hc j)).1).1
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hc j)).1).2
      · exact Int.modEq_iff_dvd.mp (Finset.mem_filter.mp (hc j)).2
    · intro ab _; ext <;> rfl
    · intro c _; rfl
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma nonVisiblePairs_ratio_le {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hN : 1 ≤ N)
    [DecidablePred (fun xy : cyclotomicSubfield p × cyclotomicSubfield p ↦
      ¬ IsVisible hp N xy.1 xy.2)] :
    (((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter
        (fun xy ↦ ¬ IsVisible hp N xy.1 xy.2)).card : ℝ) ≤
      4 * (5 / 9 : ℝ) ^ (p - 3) * ((cyclotomicBox p N).card : ℝ) ^ 2 := by
  classical
  set M := 2 * N + 1
  have hM3 : 3 ≤ M := by omega
  have hBcard : (cyclotomicBox p N).card = M ^ (p - 1) := card_cyclotomicBox hp N
  have h_img :
      (cyclotomicBox p N ×ˢ cyclotomicBox p N).filter (fun xy ↦ ¬ IsVisible hp N xy.1 xy.2) =
        ((boxCoords p N ×ˢ boxCoords p N).filter
            (fun ab ↦ ¬ IsVisible hp N (fromIntCoords p ab.1) (fromIntCoords p ab.2))).image
          (fun ab ↦ (fromIntCoords p ab.1, fromIntCoords p ab.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, cyclotomicBox_def]
    constructor
    · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hnot⟩
      exact ⟨(a, b), ⟨⟨ha, hb⟩, hnot⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hnot⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hnot⟩
  have hinj : Function.Injective
      (fun ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ) ↦
        (fromIntCoords p ab.1, fromIntCoords p ab.2)) := fun ab₁ ab₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (fromIntCoords_injective hp h1) (fromIntCoords_injective hp h2)
  have hsub :
      (boxCoords p N ×ˢ boxCoords p N).filter
          (fun ab ↦ ¬ IsVisible hp N (fromIntCoords p ab.1) (fromIntCoords p ab.2)) ⊆
        ((boxCoords p N).image (fun a ↦ (a, a))) ∪
          (Finset.Icc 2 (2 * N)).biUnion (fun q ↦
            (boxCoords p N ×ˢ boxCoords p N).filter
              (fun ab ↦ ∀ j : Fin (p - 1), (q : ℤ) ∣ ab.2 j - ab.1 j)) := by
    intro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    rcases pair_not_visible_cases hp hab.1.1 hab.1.2 hab.2 with heq | ⟨q, hq, hdvd⟩
    · left; dsimp only at heq; exact ⟨a, hab.1.1, by rw [heq]⟩
    · right; exact ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hab.1, hdvd⟩⟩
  have hcard_le :
      ((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter
          (fun xy ↦ ¬ IsVisible hp N xy.1 xy.2)).card ≤
        (boxCoords p N).card +
          ∑ q ∈ Finset.Icc 2 (2 * N), (eqModPairs N q).card ^ (p - 1) := by
    rw [h_img, Finset.card_image_of_injective _ hinj]
    calc ((boxCoords p N ×ˢ boxCoords p N).filter _).card
        ≤ (((boxCoords p N).image (fun a ↦ (a, a))) ∪ _).card := Finset.card_le_card hsub
      _ ≤ ((boxCoords p N).image (fun a ↦ (a, a))).card +
            ((Finset.Icc 2 (2 * N)).biUnion _).card := Finset.card_union_le _ _
      _ ≤ (boxCoords p N).card +
            ∑ q ∈ Finset.Icc 2 (2 * N), ((boxCoords p N ×ˢ boxCoords p N).filter
              (fun ab ↦ ∀ j : Fin (p - 1), (q : ℤ) ∣ ab.2 j - ab.1 j)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le
      _ = (boxCoords p N).card +
            ∑ q ∈ Finset.Icc 2 (2 * N), (eqModPairs N q).card ^ (p - 1) := by
          congr 1; exact Finset.sum_congr rfl fun q _ ↦ card_filter_all_dvd_le
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ (2 * (p - 1)) := by positivity
  have hden_eq : ((cyclotomicBox p N).card : ℝ) ^ 2 = (M : ℝ) ^ (2 * (p - 1)) := by
    rw [hBcard]; push_cast; rw [← pow_mul, mul_comm]
  have hp_split : p - 1 = (p - 3) + 2 := by omega
  have hdiag : ((boxCoords p N).card : ℝ) / (M : ℝ) ^ (2 * (p - 1)) ≤ (5 / 9 : ℝ) ^ (p - 3) := by
    rw [card_boxCoords]; push_cast
    rw [show (2 * (N : ℝ) + 1) = (M : ℝ) by dsimp only [M]; push_cast; ring,
      show 2 * (p - 1) = (p - 1) + (p - 1) by omega, pow_add,
      div_mul_cancel_left₀ (by positivity), ← inv_pow, hp_split, pow_add]
    have hMinv : (M : ℝ)⁻¹ ≤ (5 / 9 : ℝ) := by
      have hMR : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : ((M : ℝ)⁻¹) ^ (p - 3) ≤ (5 / 9 : ℝ) ^ (p - 3) :=
      pow_le_pow_left₀ (by positivity) hMinv (p - 3)
    have h2 : ((M : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (hMinv.trans (by norm_num))
    exact (mul_le_of_le_one_right (by positivity) h2).trans h1
  have hratio_term : ∀ q : ℕ,
      ((eqModPairs N q).card : ℝ) ^ (p - 1) / (M : ℝ) ^ (2 * (p - 1)) =
        (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) := fun q ↦ by
    rw [div_pow, ← pow_mul, mul_comm 2 (p - 1)]
  have hq_pow : ∀ q : ℕ,
      ((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2 ≤ 5 / 9 →
        (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) ≤ (5 / 9 : ℝ) ^ (p - 3) := by
    intro q hq
    calc (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1)
        ≤ (5 / 9 : ℝ) ^ (p - 1) := pow_le_pow_left₀ (by positivity) hq (p - 1)
      _ ≤ (5 / 9 : ℝ) ^ (p - 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hq2 := hq_pow 2 (eqModPairs_ratio_two hN)
  have hq3 := hq_pow 3 ((eqModPairs_ratio_three hN).trans (by norm_num))
  have htail :
      ∑ q ∈ Finset.Icc 4 (2 * N), (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) ≤
        (5 / 9 : ℝ) ^ (p - 3) := by
    have hterm : ∀ q ∈ Finset.Icc 4 (2 * N),
        (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) ≤
          (5 / 16 : ℝ) ^ (p - 3) * (25 / 16 : ℝ) * (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
      have hqR1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hq_bound : ((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2 ≤ 5 / (4 * (q : ℝ)) :=
        eqModPairs_ratio_ge_four hN hq.1 hq.2
      have hpow : (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) ≤
          (5 / (4 * (q : ℝ))) ^ (p - 3) * (5 / (4 * (q : ℝ))) ^ 2 := by
        calc (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1)
            ≤ (5 / (4 * (q : ℝ))) ^ (p - 1) := pow_le_pow_left₀ (by positivity) hq_bound (p - 1)
          _ = (5 / (4 * (q : ℝ))) ^ (p - 3) * (5 / (4 * (q : ℝ))) ^ 2 := by rw [hp_split, pow_add]
      have h516 : (5 / (4 * (q : ℝ))) ^ (p - 3) ≤ (5 / 16 : ℝ) ^ (p - 3) := by
        refine pow_le_pow_left₀ (by positivity) ?_ (p - 3)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hsq_tele : (5 / (4 * (q : ℝ))) ^ 2 ≤
          (25 / 16 : ℝ) * (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
        have hdiff : (25 / 16 : ℝ) * (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) -
            (5 / (4 * (q : ℝ))) ^ 2 = 25 / (16 * (q : ℝ) ^ 2 * ((q : ℝ) - 1)) := by
          field_simp [hqR1.ne', (by linarith : (q : ℝ) ≠ 0)]; ring
        linarith [show (0 : ℝ) ≤ 25 / (16 * (q : ℝ) ^ 2 * ((q : ℝ) - 1)) by positivity]
      calc (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1)
          ≤ (5 / (4 * (q : ℝ))) ^ (p - 3) * (5 / (4 * (q : ℝ))) ^ 2 := hpow
        _ ≤ (5 / 16 : ℝ) ^ (p - 3) *
              ((25 / 16 : ℝ) * (1 / ((q : ℝ) - 1) - 1 / (q : ℝ))) :=
            mul_le_mul h516 hsq_tele (by positivity) (by positivity)
        _ = (5 / 16 : ℝ) ^ (p - 3) * (25 / 16 : ℝ) *
              (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by ring
    calc ∑ q ∈ Finset.Icc 4 (2 * N), (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1)
        ≤ ∑ q ∈ Finset.Icc 4 (2 * N),
            (5 / 16 : ℝ) ^ (p - 3) * (25 / 16 : ℝ) * (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (5 / 16 : ℝ) ^ (p - 3) * (25 / 16 : ℝ) *
            ∑ q ∈ Finset.Icc 4 (2 * N), (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (5 / 16 : ℝ) ^ (p - 3) * (25 / 16 : ℝ) * (1 / 3 : ℝ) := by
          rw [sum_Icc_telescope 4 (2 * N) (by omega)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs
          · have h2N : (0 : ℝ) ≤ 1 / ((2 * N : ℕ) : ℝ) := by positivity
            linarith
          · norm_num
      _ ≤ (5 / 9 : ℝ) ^ (p - 3) := by
          have hpow59 : (5 / 16 : ℝ) ^ (p - 3) ≤ (5 / 9 : ℝ) ^ (p - 3) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) (p - 3)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 16) (p - 3)]
  have hIcc_sum :
      ∑ q ∈ Finset.Icc 2 (2 * N), (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) ≤
        3 * (5 / 9 : ℝ) ^ (p - 3) := by
    have hsplit : Finset.Icc 2 (2 * N) ⊆ {2, 3} ∪ Finset.Icc 4 (2 * N) := fun q hq ↦ by
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Icc 4 (2 * N)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hq1 hq2
      omega
    calc ∑ q ∈ Finset.Icc 2 (2 * N), (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1)
        ≤ ∑ q ∈ ({2, 3} ∪ Finset.Icc 4 (2 * N)),
            (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ by positivity
      _ = (∑ q ∈ ({2, 3} : Finset ℕ),
              (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1)) +
            ∑ q ∈ Finset.Icc 4 (2 * N),
              (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) :=
          Finset.sum_union hdisj
      _ ≤ (5 / 9 : ℝ) ^ (p - 3) + (5 / 9 : ℝ) ^ (p - 3) + (5 / 9 : ℝ) ^ (p - 3) := by
          rw [Finset.sum_pair (by omega)]; linarith [hq2, hq3, htail]
      _ = 3 * (5 / 9 : ℝ) ^ (p - 3) := by ring
  have hcard_leR :
      (((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter
          (fun xy ↦ ¬ IsVisible hp N xy.1 xy.2)).card : ℝ) ≤
        ((boxCoords p N).card : ℝ) +
          ∑ q ∈ Finset.Icc 2 (2 * N), ((eqModPairs N q).card : ℝ) ^ (p - 1) := by
    exact_mod_cast hcard_le
  rw [← div_le_iff₀ (by rw [hden_eq]; exact hM2_pos), hden_eq]
  calc (((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter _).card : ℝ) / (M : ℝ) ^ (2 * (p - 1))
      ≤ (((boxCoords p N).card : ℝ) +
            ∑ q ∈ Finset.Icc 2 (2 * N), ((eqModPairs N q).card : ℝ) ^ (p - 1)) /
          (M : ℝ) ^ (2 * (p - 1)) := div_le_div_of_nonneg_right hcard_leR hM2_pos.le
    _ = ((boxCoords p N).card : ℝ) / (M : ℝ) ^ (2 * (p - 1)) +
          ∑ q ∈ Finset.Icc 2 (2 * N), (((eqModPairs N q).card : ℝ) / (M : ℝ) ^ 2) ^ (p - 1) := by
        rw [add_div, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun q _ ↦ hratio_term q
    _ ≤ (5 / 9 : ℝ) ^ (p - 3) + 3 * (5 / 9 : ℝ) ^ (p - 3) := add_le_add hdiag hIcc_sum
    _ = 4 * (5 / 9 : ℝ) ^ (p - 3) := by ring

private lemma sum_piFinset_two_coords_fun {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) {j k : ι} (hjk : j ≠ k) (F : α → α → ℝ) :
    (S.card : ℝ) ^ 2 * ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), F (a j) (a k) =
      ((Fintype.piFinset fun _ : ι ↦ S).card : ℝ) * ∑ xy ∈ S ×ˢ S, F xy.1 xy.2 := by
  classical
  let rest := Fintype.piFinset fun _ : {i : ι // i ≠ j ∧ i ≠ k} ↦ S
  let fwd : (ι → α) → (α × α) × ({i : ι // i ≠ j ∧ i ≠ k} → α) :=
    fun a ↦ ((a j, a k), fun m ↦ a m.1)
  let bwd : (α × α) × ({i : ι // i ≠ j ∧ i ≠ k} → α) → (ι → α) :=
    fun x m ↦ if h1 : m = j then x.1.1 else if h2 : m = k then x.1.2 else x.2 ⟨m, h1, h2⟩
  have hmem_fwd : ∀ a ∈ Fintype.piFinset (fun _ : ι ↦ S), fwd a ∈ (S ×ˢ S) ×ˢ rest := by
    intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [Finset.mem_product, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨⟨ha j, ha k⟩, fun m ↦ ha m.1⟩
  have hmem_bwd : ∀ x ∈ (S ×ˢ S) ×ˢ rest, bwd x ∈ Fintype.piFinset (fun _ : ι ↦ S) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_product, Fintype.mem_piFinset] at hx
    rw [Fintype.mem_piFinset]
    intro m; dsimp only [bwd]; split_ifs
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2 _
  have hleft : ∀ a ∈ Fintype.piFinset (fun _ : ι ↦ S), bwd (fwd a) = a :=
    fun a _ ↦ by
      ext m; dsimp only [fwd, bwd]; split_ifs with hm1 hm2
      · rw [hm1]
      · rw [hm2]
      · rfl
  have hright : ∀ x ∈ (S ×ˢ S) ×ˢ rest, fwd (bwd x) = x := fun x _ ↦ by
    ext1
    · dsimp only [fwd, bwd]; simp [hjk.symm]
    · ext m; dsimp only [fwd, bwd]; simp [m.2.1, m.2.2]
  have hcard : (Fintype.piFinset fun _ : ι ↦ S).card = S.card ^ 2 * rest.card := by
    rw [sq, ← Finset.card_product, ← Finset.card_product]
    exact Finset.card_nbij' fwd bwd
      (fun a ha ↦ Finset.mem_coe.mpr (hmem_fwd a (Finset.mem_coe.mp ha)))
      (fun x hx ↦ Finset.mem_coe.mpr (hmem_bwd x (Finset.mem_coe.mp hx)))
      (fun a ha ↦ hleft a (Finset.mem_coe.mp ha))
      (fun x hx ↦ hright x (Finset.mem_coe.mp hx))
  have hsum : ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), F (a j) (a k) =
      (rest.card : ℝ) * ∑ xy ∈ S ×ˢ S, F xy.1 xy.2 := by
    have hnb : ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), F (a j) (a k) =
        ∑ x ∈ (S ×ˢ S) ×ˢ rest, F x.1.1 x.1.2 :=
      Finset.sum_nbij' fwd bwd hmem_fwd hmem_bwd hleft hright (fun _ _ ↦ rfl)
    rw [hnb, Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, hcard]
  push_cast
  ring

private lemma card_piFinset_filter_pair {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) {j k : ι} (hjk : j ≠ k) (P : α → α → Prop)
    [∀ x y, Decidable (P x y)] :
    ((Fintype.piFinset fun _ : ι ↦ S).filter (fun a ↦ P (a j) (a k))).card * S.card ^ 2 =
      ((S ×ˢ S).filter (fun xy ↦ P xy.1 xy.2)).card *
        (Fintype.piFinset fun _ : ι ↦ S).card := by
  have h := sum_piFinset_two_coords_fun S hjk (fun x y ↦ if P x y then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole] at h
  have hR : (((Fintype.piFinset fun _ : ι ↦ S).filter (fun a ↦ P (a j) (a k))).card : ℝ) *
      (S.card : ℝ) ^ 2 =
      (((S ×ˢ S).filter (fun xy ↦ P xy.1 xy.2)).card : ℝ) *
        ((Fintype.piFinset fun _ : ι ↦ S).card : ℝ) := by
    linarith
  exact_mod_cast hR

private lemma piFinset_union_pair_bound {K : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset α) (P : α → α → Prop) [∀ x y, Decidable (P x y)] (c : ℝ)
    (hc : (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) ≤ c * (S.card : ℝ) ^ 2) :
    (((Fintype.piFinset fun _ : Fin K ↦ S) \
        (Fintype.piFinset fun _ : Fin K ↦ S).filter
          (fun a ↦ ∀ j k : Fin K, j < k → P (a j) (a k))).card : ℝ) ≤
      (K : ℝ) ^ 2 * c * (S.card : ℝ) ^ K := by
  by_cases hK0 : K = 0
  · subst hK0
    set BK := Fintype.piFinset fun _ : Fin 0 ↦ S
    have hgood : BK.filter (fun a ↦ ∀ j k : Fin 0, j < k → P (a j) (a k)) = BK := by
      rw [Finset.filter_eq_self]
      intro _ _ j; exact Fin.elim0 j
    rw [hgood, Finset.sdiff_self, Finset.card_empty]
    simp
  · by_cases hS0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSe
      have hBKe : (Fintype.piFinset fun _ : Fin K ↦ (∅ : Finset α)) = ∅ := by
        ext a
        simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
        intro h; exact h ⟨0, Nat.pos_of_ne_zero hK0⟩
      rw [hBKe, Finset.filter_empty, Finset.sdiff_self, Finset.card_empty, Finset.card_empty]
      simp [hK0]
    · set BK := Fintype.piFinset fun _ : Fin K ↦ S
      set good := BK.filter (fun a ↦ ∀ j k : Fin K, j < k → P (a j) (a k))
      set pairs : Finset (Fin K × Fin K) :=
        (Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 < jk.2)
      have hsub : BK \ good ⊆
          pairs.biUnion (fun jk ↦ BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))) := by
        intro a ha
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at ha
        have hnot : ¬ ∀ j k : Fin K, j < k → P (a j) (a k) := ha.2 ha.1
        push Not at hnot
        rcases hnot with ⟨j, k, hjk, hP⟩
        exact Finset.mem_biUnion.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩,
          Finset.mem_filter.mpr ⟨ha.1, hP⟩⟩
      have hBK_card : (BK.card : ℝ) = (S.card : ℝ) ^ K := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
        positivity
      have hc0 : 0 ≤ c := by
        have h0 : 0 ≤ (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) := by positivity
        nlinarith
      have hterm : ∀ jk ∈ pairs,
          ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) ≤ c * (S.card : ℝ) ^ K := by
        intro jk hjk
        rw [Finset.mem_filter] at hjk
        have hcard_eq :
            ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) * (S.card : ℝ) ^ 2 =
              (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) * (S.card : ℝ) ^ K := by
          rw [← hBK_card]
          exact_mod_cast card_piFinset_filter_pair S hjk.2.ne (fun x y ↦ ¬ P x y)
        have hmul : ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) * (S.card : ℝ) ^ 2 ≤
            c * (S.card : ℝ) ^ K * (S.card : ℝ) ^ 2 := by
          rw [hcard_eq]
          have h1 : (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) * (S.card : ℝ) ^ K ≤
              (c * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          linarith
        exact le_of_mul_le_mul_right hmul hSpos
      have hpairs_le : (pairs.card : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hle : pairs.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hle
        exact_mod_cast hle
      have hsum : ((BK \ good).card : ℝ) ≤
          ∑ jk ∈ pairs, ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hsum2 : ∑ jk ∈ pairs, ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) ≤
          (pairs.card : ℝ) * (c * (S.card : ℝ) ^ K) := by
        simpa [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul pairs _ (c * (S.card : ℝ) ^ K) hterm
      calc ((BK \ good).card : ℝ)
          ≤ (pairs.card : ℝ) * (c * (S.card : ℝ) ^ K) := hsum.trans hsum2
        _ ≤ (K : ℝ) ^ 2 * (c * (S.card : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right hpairs_le (by positivity)
        _ = (K : ℝ) ^ 2 * c * (S.card : ℝ) ^ K := by ring

/-- Positive density lower bound for self-visible $K$-polytopes: for any integer $K \ge 2$,
there exists a prime $p_0$ such that for every prime $p \ge p_0$ and every integer $N \ge 1$,
$\#\Omega_K(p, N) \ge (\#\mathscr{B}(p, N))^K / 2$. -/
theorem selfVisiblePolytopes_density_ge {K : ℕ} (hK : 2 ≤ K) :
    ∃ p₀ : ℕ, p₀.Prime ∧
      ∀ {p : ℕ} (hp : p.Prime), p₀ ≤ p → ∀ {N : ℕ}, 1 ≤ N →
        ((cyclotomicBox p N).card : ℝ) ^ K / 2 ≤
          ((selfVisiblePolytopes hp N K).card : ℝ) := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    positivity
  have htarget : 0 < (1 : ℝ) / (8 * (K : ℝ) ^ 2) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one htarget (by norm_num : (5 / 9 : ℝ) < 1)
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (max 5 (m + 3))
  refine ⟨p₀, hp₀_prime, fun {p} hp hp_ge {N} hN ↦ ?_⟩
  have hp5 : 5 ≤ p := ((le_max_left 5 (m + 3)).trans hp₀_ge).trans hp_ge
  have hpm : m ≤ p - 3 := by
    have := ((le_max_right 5 (m + 3)).trans hp₀_ge).trans hp_ge
    omega
  have hpow_le : (5 / 9 : ℝ) ^ (p - 3) ≤ (5 / 9 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpm
  have hc_bound : (K : ℝ) ^ 2 * (4 * (5 / 9 : ℝ) ^ (p - 3)) ≤ 1 / 2 := by
    have hlt : 4 * (K : ℝ) ^ 2 * (5 / 9 : ℝ) ^ (p - 3) < 1 / 2 := by
      have : (5 / 9 : ℝ) ^ (p - 3) < 1 / (8 * (K : ℝ) ^ 2) := hpow_le.trans_lt hm
      calc 4 * (K : ℝ) ^ 2 * (5 / 9 : ℝ) ^ (p - 3)
          < 4 * (K : ℝ) ^ 2 * (1 / (8 * (K : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_left this (by positivity)
        _ = 1 / 2 := by field_simp [hKpos.ne']; ring
    linarith
  set B := cyclotomicBox p N
  set BK := Fintype.piFinset fun _ : Fin K ↦ B
  have hsdiff_bound := piFinset_union_pair_bound (K := K) B (IsVisible hp N)
    (4 * (5 / 9 : ℝ) ^ (p - 3)) (nonVisiblePairs_ratio_le hp hp5 hN)
  have hBK_card : (BK.card : ℝ) = (B.card : ℝ) ^ K := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hsub_sv : selfVisiblePolytopes hp N K ⊆ BK := by
    intro α hα
    rw [mem_selfVisiblePolytopes_iff] at hα
    exact Fintype.mem_piFinset.mpr hα.1
  have h_eq_fil : selfVisiblePolytopes hp N K =
      BK.filter (fun α ↦ ∀ j k : Fin K, j < k → IsVisible hp N (α j) (α k)) := by
    ext α
    simp only [mem_selfVisiblePolytopes_iff, Finset.mem_filter, Fintype.mem_piFinset, BK]
    rw [isSelfVisible_def]
  have hsdiff_eq : (BK \ selfVisiblePolytopes hp N K).card =
      BK.card - (selfVisiblePolytopes hp N K).card := Finset.card_sdiff_of_subset hsub_sv
  have hsdiff_leR : ((BK.card : ℝ) - (selfVisiblePolytopes hp N K).card : ℝ) ≤
      (B.card : ℝ) ^ K / 2 := by
    have hcast : ((BK \ selfVisiblePolytopes hp N K).card : ℝ) =
        (BK.card : ℝ) - ((selfVisiblePolytopes hp N K).card : ℝ) := by
      rw [hsdiff_eq, Nat.cast_sub (Finset.card_le_card hsub_sv)]
    rw [← hcast, h_eq_fil]
    calc ((BK \ BK.filter (fun α ↦ ∀ j k : Fin K, j < k →
            IsVisible hp N (α j) (α k))).card : ℝ)
        ≤ (K : ℝ) ^ 2 * (4 * (5 / 9 : ℝ) ^ (p - 3)) * (B.card : ℝ) ^ K := hsdiff_bound
      _ ≤ (1 / 2 : ℝ) * (B.card : ℝ) ^ K := mul_le_mul_of_nonneg_right hc_bound (by positivity)
      _ = (B.card : ℝ) ^ K / 2 := by ring
  rw [hBK_card] at hsdiff_leR
  linarith

/-- For any integer $K \ge 2$, the set $\Omega_K(p, N)$ of self-visible $K$-polytopes is
nonempty for all sufficiently large primes $p$ and all $N \ge 1$. -/
theorem selfVisiblePolytopes_nonempty {K : ℕ} (hK : 2 ≤ K) :
    ∃ p₀ : ℕ, p₀.Prime ∧
      ∀ {p : ℕ} (hp : p.Prime), p₀ ≤ p → ∀ {N : ℕ}, 1 ≤ N →
        (selfVisiblePolytopes hp N K).Nonempty := by
  obtain ⟨p₀, hp₀, hdens⟩ := selfVisiblePolytopes_density_ge hK
  refine ⟨p₀, hp₀, fun {p} hp hp_ge {N} hN ↦ ?_⟩
  have hBpos : 0 < ((cyclotomicBox p N).card : ℝ) ^ K := by
    rw [card_cyclotomicBox hp N]
    positivity
  have hpos : (0 : ℝ) < ((selfVisiblePolytopes hp N K).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (hdens hp hp_ge hN)
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

end Papers.arxiv_2410_14473
