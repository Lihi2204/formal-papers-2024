module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import Papers.arxiv_2410_04948.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Ferguson–Sothanaphan Spectral Non-Tile $B \subseteq \mathbb{Z}_p^4$

This module formalizes the recalled spectral non-tile $B \subseteq H = \mathbb{Z}_p^4$ of
cardinality $2p$ for every odd prime $p$ from Section 3 of Kiss, Londner, Matolcsi, and Somlai,
*A lonely weak tile* (`arXiv:2410.04948`, `main.tex:208, 272–274`, citing Ferguson and Sothanaphan
`[nontilep]`):

1. **Carrier and Dual Characters of $H = \mathbb{Z}_p^4$** (`main.tex:272–274`):
   - `GroupH`, `charH`, `charHEquiv` identifying $H = \mathbb{Z}_p^4$ with $\hat{H}$ via
     $\rho(v) = \omega_p^{\langle \rho, v \rangle}$ (`ZMod.piAddChar`).
2. **Quadratic Non-Residue and Quadratic Character-Sum Identity on $\mathbb{Z}_p$**:
   - `exists_not_isSquare_zmod`, `nonresidueMod`, and the vanishing of the paired Gauss-type sum
     $\sum_{x \in \mathbb{Z}_p} e_p(u x^2) + \sum_{y \in \mathbb{Z}_p} e_p(u n y^2) = 0$ for
     any non-square $n \in \mathbb{Z}_p$ and $u \ne 0$ (`sum_stdAddChar_sq_add_nonresidue_sq`).
3. **Ferguson–Sothanaphan Spectral Set $B \subseteq \mathbb{Z}_p^4$** (`main.tex:208`):
   - Explicit two-branch set `fergusonSothanaphanB` of cardinality $2p$
     (`ncard_fergusonSothanaphanB`) and explicit dual spectrum `fergusonSothanaphanSpectrum`
     of cardinality $2p$ (`ncard_fergusonSothanaphanSpectrum`).
   - Direct verification of pairwise orthogonality (`isPairwiseOrthogonalOn_fergusonSothanaphanB`),
     spectrality (`isSpectrum_fergusonSothanaphanB`, `isSpectral_fergusonSothanaphanB`),
     non-tiling (`not_isTile_fergusonSothanaphanB`, since $2p \nmid p^4$ for odd prime $p$),
     and positive-definite weak tiling (`pdTilesWeakly_fergusonSothanaphanB`).
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2410_04948

/-! ### 1. Carrier and Dual Characters of $H = \mathbb{Z}_p^4$ -/

/-- The finite abelian group $H = \mathbb{Z}_p^4$ (`main.tex:208, 272`). -/
abbrev GroupH (p : ℕ) : Type := Fin 4 → ZMod p

/-- The additive character $\rho \in \hat{H}$ associated to a frequency vector
$\rho \in \mathbb{Z}_p^4$, acting by $v \mapsto \omega_p^{\langle \rho, v \rangle}$
(`main.tex:273`). -/
noncomputable def charH (p : ℕ) [NeZero p] (ρ : GroupH p) : AddChar (GroupH p) ℂ :=
  ZMod.piAddChar p ρ

theorem charH_def (p : ℕ) [NeZero p] (ρ : GroupH p) :
    charH p ρ = ZMod.piAddChar p ρ := by rfl

@[simp]
theorem charH_apply (p : ℕ) [NeZero p] (ρ v : GroupH p) :
    charH p ρ v = ZMod.stdAddChar (ρ ⬝ᵥ v) :=
  ZMod.piAddChar_apply p ρ v

@[simp]
theorem charH_zero (p : ℕ) [NeZero p] :
    charH p 0 = 0 :=
  ZMod.piAddChar_zero_left p

theorem charH_add (p : ℕ) [NeZero p] (ρ₁ ρ₂ : GroupH p) :
    charH p (ρ₁ + ρ₂) = charH p ρ₁ + charH p ρ₂ :=
  ZMod.piAddChar_add_left p ρ₁ ρ₂

theorem charH_neg (p : ℕ) [NeZero p] (ρ : GroupH p) :
    charH p (-ρ) = -charH p ρ :=
  ZMod.piAddChar_neg_left p ρ

theorem charH_sub (p : ℕ) [NeZero p] (ρ₁ ρ₂ : GroupH p) :
    charH p (ρ₁ - ρ₂) = charH p ρ₁ - charH p ρ₂ := by
  rw [sub_eq_add_neg, charH_add, charH_neg, ← sub_eq_add_neg]

theorem charH_injective (p : ℕ) [NeZero p] :
    Function.Injective (charH p) :=
  ZMod.piAddChar_injective p

/-- The canonical isomorphism $H \simeq_+ \hat{H}$ identifying $\mathbb{Z}_p^4$ with its dual
group (`main.tex:273`). -/
noncomputable def charHEquiv (p : ℕ) [NeZero p] : GroupH p ≃+ AddChar (GroupH p) ℂ :=
  ZMod.piAddCharEquiv (Fin 4) p

theorem charHEquiv_def (p : ℕ) [NeZero p] :
    charHEquiv p = ZMod.piAddCharEquiv (Fin 4) p := by rfl

@[simp]
theorem charHEquiv_apply (p : ℕ) [NeZero p] (ρ : GroupH p) :
    charHEquiv p ρ = charH p ρ :=
  ZMod.piAddCharEquiv_apply (Fin 4) p ρ

/-! ### 2. Quadratic Non-Residue and Quadratic Character-Sum Identity on $\mathbb{Z}_p$ -/

private theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact hp.ne_one h1
  · exact hp2 h2'

private theorem four_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod p hp2
  have h4 : (4 : ZMod p) = (2 : ZMod p) * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

/-- Every odd prime field $\mathbb{Z}_p$ contains a quadratic non-residue. -/
theorem exists_not_isSquare_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ n : ZMod p, ¬ IsSquare n := by
  have hnotinj : ¬ Function.Injective (fun x : ZMod p ↦ x ^ 2) := by
    intro hinj
    have h1 : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
    have heq : (1 : ZMod p) = -1 := hinj h1
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + -1 := by rw [← heq]
        _ = 0 := add_neg_cancel 1
    exact two_ne_zero_zmod p hp2 h2
  have hnotsurj : ¬ Function.Surjective (fun x : ZMod p ↦ x ^ 2) :=
    fun hsurj ↦ hnotinj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective, not_forall] at hnotsurj
  rcases hnotsurj with ⟨n, hn⟩
  refine ⟨n, fun hsq ↦ hn ?_⟩
  rcases hsq with ⟨x, rfl⟩
  exact ⟨x, sq x⟩

/-- A fixed quadratic non-residue $n \in \mathbb{Z}_p$ for an odd prime $p$. -/
noncomputable def nonresidueMod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ZMod p :=
  Classical.choose (exists_not_isSquare_zmod p hp2)

theorem not_isSquare_nonresidueMod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsSquare (nonresidueMod p hp2) :=
  Classical.choose_spec (exists_not_isSquare_zmod p hp2)

theorem nonresidueMod_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    nonresidueMod p hp2 ≠ 0 := by
  intro h0
  apply not_isSquare_nonresidueMod p hp2
  rw [h0]
  exact ⟨0, by ring⟩

private theorem card_sq_fiber_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = a ^ 2).card = 2 := by
  have hne : a ≠ -a := by
    intro h
    have h2a : (2 : ZMod p) * a = 0 := by
      calc
        (2 : ZMod p) * a = a + a := two_mul a
        _ = a + -a := by rw [← h]
        _ = 0 := add_neg_cancel a
    exact (mul_ne_zero (two_ne_zero_zmod p hp2) ha) h2a
  have hset : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = a ^ 2) = {a, -a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg
  rw [hset, Finset.card_pair hne]

private theorem card_sq_add_nonresidue_sq_fiber {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {n : ZMod p} (hn : ¬ IsSquare n) (r : ZMod p) :
    (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = r).card +
        (Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = r).card = 2 := by
  have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ ⟨0, by ring⟩)
  by_cases hr0 : r = 0
  · subst hr0
    have h1 : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = 0) = {0} := by
      ext x; simp
    have h2 : (Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = 0) = {0} := by
      ext y; simp [hn0]
    rw [h1, h2, Finset.card_singleton]
  · by_cases hsq : IsSquare r
    · rcases hsq with ⟨a, rfl⟩
      have ha : a ≠ 0 := fun h0 ↦ hr0 (by simp [h0])
      have h1 : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = a * a).card = 2 := by
        simpa [sq] using card_sq_fiber_eq_two hp2 ha
      have h2 : (Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = a * a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero, mul_zero] at hy
          exact hr0 hy.symm
        apply hn
        refine ⟨a * y⁻¹, ?_⟩
        field_simp [hy0]
        simpa [sq] using hy
      rw [h1, h2, Finset.card_empty]
    · have h1 : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hsq ⟨x, by rw [← hx, sq]⟩
      have hq_n : quadraticChar (ZMod p) n = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hn
      have hq_r : quadraticChar (ZMod p) r = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      have hq_rn : quadraticChar (ZMod p) (r * n) = 1 := by
        rw [map_mul, hq_r, hq_n]
        norm_num
      have hsq_rn : IsSquare (r * n) :=
        (quadraticChar_one_iff_isSquare (mul_ne_zero hr0 hn0)).mp hq_rn
      rcases hsq_rn with ⟨a, ha_eq⟩
      let b : ZMod p := a * n⁻¹
      have hb0 : b ≠ 0 := by
        intro hb
        have ha0 : a = 0 := by
          have := congr_arg (· * n) hb
          simp only [b, inv_mul_cancel_right₀ hn0, zero_mul] at this
          exact this
        have : r * n = 0 := by rw [ha_eq, ha0, mul_zero]
        exact mul_ne_zero hr0 hn0 this
      have hnb : n * b ^ 2 = r := by
        dsimp [b]
        have : n * (a * n⁻¹) ^ 2 = (a * a) * n⁻¹ := by
          field_simp [hn0]
        rw [this, ← ha_eq, mul_inv_cancel_right₀ hn0]
      have hfilt : (Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = r) =
          (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = b ^ 2) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hnb]
        exact mul_right_inj' hn0
      rw [h1, Finset.card_empty, zero_add, hfilt, card_sq_fiber_eq_two hp2 hb0]

/-- For an odd prime $p$ and any quadratic non-residue $n \in \mathbb{Z}_p$, summing any function
$f : \mathbb{Z}_p \to \mathbb{C}$ over $x^2$ and $n y^2$ covers every element of $\mathbb{Z}_p$
with total multiplicity $2$. -/
theorem sum_sq_add_nonresidue_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {n : ZMod p} (hn : ¬ IsSquare n) (f : ZMod p → ℂ) :
    (∑ x : ZMod p, f (x ^ 2)) + (∑ y : ZMod p, f (n * y ^ 2)) =
      2 * ∑ r : ZMod p, f r := by
  have hfib1 : (∑ x : ZMod p, f (x ^ 2)) =
      ∑ r : ZMod p, ((Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = r).card : ℂ) * f r := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod p)) (fun x : ZMod p ↦ x ^ 2)
      (fun x ↦ f (x ^ 2))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : (∑ x ∈ Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = r, f (x ^ 2)) =
        ∑ _x ∈ Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = r, f r :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hfib2 : (∑ y : ZMod p, f (n * y ^ 2)) =
      ∑ r : ZMod p, ((Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = r).card : ℂ) * f r := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod p)) (fun y : ZMod p ↦ n * y ^ 2)
      (fun y ↦ f (n * y ^ 2))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : (∑ y ∈ Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = r, f (n * y ^ 2)) =
        ∑ _y ∈ Finset.univ.filter fun y : ZMod p ↦ n * y ^ 2 = r, f r :=
      Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfib1, hfib2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← add_mul, ← Nat.cast_add, card_sq_add_nonresidue_sq_fiber hp2 hn r]
  norm_num

private theorem sum_stdAddChar_mul_eq_zero {p : ℕ} [Fact p.Prime]
    {u : ZMod p} (hu : u ≠ 0) :
    ∑ r : ZMod p, ZMod.stdAddChar (u * r) = 0 := by
  have h1 : (∑ r : ZMod p, ZMod.stdAddChar (u * r)) =
      ∑ r : ZMod p, ZMod.stdAddChar r :=
    Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ fun _ ↦ rfl
  rw [h1, AddChar.sum_eq_ite]
  have hne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 0 := by
    intro h0
    have hval := congr_fun (congr_arg DFunLike.coe h0) (1 : ZMod p)
    have h01 : (1 : ZMod p) = 0 := ZMod.injective_stdAddChar (by simpa using hval)
    exact one_ne_zero h01
  simp [hne]

/-- Paired quadratic character-sum identity on $\mathbb{Z}_p$: for an odd prime $p$, a quadratic
non-residue $n \in \mathbb{Z}_p$, and any nonzero $u \in \mathbb{Z}_p$,
$\sum_x e_p(u x^2) + \sum_y e_p(u n y^2) = 0$. -/
theorem sum_stdAddChar_sq_add_nonresidue_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {n u : ZMod p} (hn : ¬ IsSquare n) (hu : u ≠ 0) :
    (∑ x : ZMod p, ZMod.stdAddChar (u * x ^ 2)) +
        (∑ y : ZMod p, ZMod.stdAddChar (u * (n * y ^ 2))) = 0 := by
  rw [sum_sq_add_nonresidue_sq hp2 hn (fun r : ZMod p ↦ ZMod.stdAddChar (u * r)),
    sum_stdAddChar_mul_eq_zero hu, mul_zero]

/-! ### 3. Ferguson–Sothanaphan Spectral Set $B \subseteq \mathbb{Z}_p^4$ of Cardinality $2p$ -/

/-- First branch $x \mapsto (x^2, x, 0, 0)$ of the Ferguson–Sothanaphan set
$B \subseteq \mathbb{Z}_p^4$ (`main.tex:208`, `[nontilep]`). -/
def fsPointB0 (p : ℕ) (x : ZMod p) : GroupH p :=
  ![x ^ 2, x, 0, 0]

theorem fsPointB0_def (p : ℕ) (x : ZMod p) :
    fsPointB0 p x = ![x ^ 2, x, 0, 0] := by rfl

/-- Second branch $y \mapsto (n y^2, 0, y, 1)$ of the Ferguson–Sothanaphan set
$B \subseteq \mathbb{Z}_p^4$ (`main.tex:208`, `[nontilep]`). -/
noncomputable def fsPointB1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p) : GroupH p :=
  ![nonresidueMod p hp2 * y ^ 2, 0, y, 1]

theorem fsPointB1_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p) :
    fsPointB1 p hp2 y = ![nonresidueMod p hp2 * y ^ 2, 0, y, 1] := by rfl

/-- The Ferguson–Sothanaphan spectral non-tile $B \subseteq H = \mathbb{Z}_p^4$ of cardinality $2p$
for an odd prime $p$ (`main.tex:208`, `[nontilep]`). -/
noncomputable def fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Set (GroupH p) :=
  Set.range (fsPointB0 p) ∪ Set.range (fsPointB1 p hp2)

theorem fergusonSothanaphanB_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    fergusonSothanaphanB p hp2 = Set.range (fsPointB0 p) ∪ Set.range (fsPointB1 p hp2) := by rfl

/-- First branch of frequencies $t \mapsto (0, t, t, (n-1)(4n)^{-1} t^2)$ in the spectrum of $B$. -/
noncomputable def fsFreqS0 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) : GroupH p :=
  ![0, t, t, (nonresidueMod p hp2 - 1) * (4 * nonresidueMod p hp2)⁻¹ * t ^ 2]

theorem fsFreqS0_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) :
    fsFreqS0 p hp2 t =
      ![0, t, t, (nonresidueMod p hp2 - 1) * (4 * nonresidueMod p hp2)⁻¹ * t ^ 2] := by rfl

/-- Second branch of frequencies $s \mapsto (1, s, n s, (n-1) 4^{-1} s^2)$ in the spectrum
of $B$. -/
noncomputable def fsFreqS1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ZMod p) : GroupH p :=
  ![1, s, nonresidueMod p hp2 * s, (nonresidueMod p hp2 - 1) * (4 : ZMod p)⁻¹ * s ^ 2]

theorem fsFreqS1_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ZMod p) :
    fsFreqS1 p hp2 s =
      ![1, s, nonresidueMod p hp2 * s, (nonresidueMod p hp2 - 1) * (4 : ZMod p)⁻¹ * s ^ 2] := by
  rfl

/-- Explicit dual spectrum $S \subseteq \hat{H}$ of cardinality $2p$ for the Ferguson–Sothanaphan
set $B \subseteq \mathbb{Z}_p^4$. -/
noncomputable def fergusonSothanaphanSpectrum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Set (AddChar (GroupH p) ℂ) :=
  charH p '' (Set.range (fsFreqS0 p hp2) ∪ Set.range (fsFreqS1 p hp2))

theorem fergusonSothanaphanSpectrum_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    fergusonSothanaphanSpectrum p hp2 =
      charH p '' (Set.range (fsFreqS0 p hp2) ∪ Set.range (fsFreqS1 p hp2)) := by rfl

private theorem fsPointB0_injective (p : ℕ) : Function.Injective (fsPointB0 p) := by
  intro x₁ x₂ h
  have h1 := congr_fun h 1
  simpa [fsPointB0] using h1

private theorem fsPointB1_injective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (fsPointB1 p hp2) := by
  intro y₁ y₂ h
  have h2 := congr_fun h 2
  simpa [fsPointB1] using h2

private theorem disjoint_range_fsPointB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Disjoint (Set.range (fsPointB0 p)) (Set.range (fsPointB1 p hp2)) := by
  rw [Set.disjoint_iff]
  rintro v ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have h3 := congr_fun (hx.trans hy.symm) 3
  simp [fsPointB0, fsPointB1] at h3

private theorem fsFreqS0_injective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (fsFreqS0 p hp2) := by
  intro t₁ t₂ h
  have h1 := congr_fun h 1
  simpa [fsFreqS0] using h1

private theorem fsFreqS1_injective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (fsFreqS1 p hp2) := by
  intro s₁ s₂ h
  have h1 := congr_fun h 1
  simpa [fsFreqS1] using h1

private theorem disjoint_range_fsFreqS (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Disjoint (Set.range (fsFreqS0 p hp2)) (Set.range (fsFreqS1 p hp2)) := by
  rw [Set.disjoint_iff]
  rintro v ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
  have h0 := congr_fun (ht.trans hs.symm) 0
  simp [fsFreqS0, fsFreqS1] at h0

theorem fergusonSothanaphanB_nonempty (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (fergusonSothanaphanB p hp2).Nonempty :=
  ⟨fsPointB0 p 0, Or.inl ⟨0, rfl⟩⟩

theorem ncard_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (fergusonSothanaphanB p hp2).ncard = 2 * p := by
  rw [fergusonSothanaphanB, Set.ncard_union_eq (disjoint_range_fsPointB p hp2)
    (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective (fsPointB0_injective p),
    Set.ncard_range_of_injective (fsPointB1_injective p hp2),
    Nat.card_eq_fintype_card, ZMod.card p]
  ring

theorem ncard_fergusonSothanaphanSpectrum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (fergusonSothanaphanSpectrum p hp2).ncard = 2 * p := by
  rw [fergusonSothanaphanSpectrum,
    Set.ncard_image_of_injective _ (charH_injective p),
    Set.ncard_union_eq (disjoint_range_fsFreqS p hp2) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective (fsFreqS0_injective p hp2),
    Set.ncard_range_of_injective (fsFreqS1_injective p hp2),
    Nat.card_eq_fintype_card, ZMod.card p]
  ring

/-- Explicit two-branch evaluation of $\hat{1}_B(\mathrm{charH}\ \rho)$ for any frequency vector
$\rho \in \mathbb{Z}_p^4$. -/
theorem fourierTransform_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ρ : GroupH p) :
    fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p ρ) =
      (∑ x : ZMod p, ZMod.stdAddChar (ρ 0 * x ^ 2 + ρ 1 * x)) +
        ∑ y : ZMod p, ZMod.stdAddChar (ρ 0 * (nonresidueMod p hp2 * y ^ 2) + ρ 2 * y + ρ 3) := by
  classical
  rw [fourierTransform_setIndicator_apply]
  have hfin :
      (Finset.univ.filter (· ∈ fergusonSothanaphanB p hp2)) =
        Finset.univ.image (fsPointB0 p) ∪ Finset.univ.image (fsPointB1 p hp2) := by
    ext v
    simp [fergusonSothanaphanB, Set.mem_range]
  have hdisj : Disjoint (Finset.univ.image (fsPointB0 p))
      (Finset.univ.image (fsPointB1 p hp2)) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    rcases Finset.mem_image.mp hv0 with ⟨x, _, hx⟩
    rcases Finset.mem_image.mp hv1 with ⟨y, _, hy⟩
    exact Set.disjoint_left.mp (disjoint_range_fsPointB p hp2) ⟨x, hx⟩ ⟨y, hy⟩
  rw [hfin, Finset.sum_union hdisj,
    Finset.sum_image (fun x₁ _ x₂ _ h ↦ fsPointB0_injective p h),
    Finset.sum_image (fun y₁ _ y₂ _ h ↦ fsPointB1_injective p hp2 h)]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [charH_apply]
    congr 1
    simp [dotProduct, Fin.sum_univ_four, fsPointB0]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [charH_apply]
    congr 1
    simp [dotProduct, Fin.sum_univ_four, fsPointB1]

private theorem fourierTransform_setIndicator_neg {E : Type*} [AddCommGroup E] [Fintype E]
    (X : Set E) (γ : AddChar E ℂ) :
    fourierTransform (setIndicator X) (-γ) =
      star (fourierTransform (setIndicator X) γ) := by
  classical
  rw [fourierTransform_setIndicator_apply, fourierTransform_setIndicator_apply]
  change (∑ x ∈ Finset.univ.filter (· ∈ X), (-γ) x) =
    (starRingEnd ℂ) (∑ x ∈ Finset.univ.filter (· ∈ X), γ x)
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

private theorem fourierTransform_fergusonSothanaphanB_linear_zero
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ρ : GroupH p}
    (h0 : ρ 0 = 0) (h1 : ρ 1 ≠ 0) (h2 : ρ 2 ≠ 0) :
    fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p ρ) = 0 := by
  rw [fourierTransform_fergusonSothanaphanB p hp2 ρ, h0]
  have hsum1 : (∑ x : ZMod p, ZMod.stdAddChar (0 * x ^ 2 + ρ 1 * x)) = 0 := by
    simpa using sum_stdAddChar_mul_eq_zero h1
  have hsum2 :
      (∑ y : ZMod p,
        ZMod.stdAddChar (0 * (nonresidueMod p hp2 * y ^ 2) + ρ 2 * y + ρ 3)) = 0 := by
    have hfac :
        (∑ y : ZMod p,
          ZMod.stdAddChar (0 * (nonresidueMod p hp2 * y ^ 2) + ρ 2 * y + ρ 3)) =
          ZMod.stdAddChar (ρ 3) * ∑ y : ZMod p, ZMod.stdAddChar (ρ 2 * y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [zero_mul, zero_add, add_comm (ρ 2 * y) (ρ 3), AddChar.map_add_eq_mul]
    rw [hfac, sum_stdAddChar_mul_eq_zero h2, mul_zero]
  rw [hsum1, hsum2, add_zero]

private theorem fourierTransform_fergusonSothanaphanB_cross_zero
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s t : ZMod p) :
    fourierTransform (setIndicator (fergusonSothanaphanB p hp2))
      (charH p (fsFreqS1 p hp2 s - fsFreqS0 p hp2 t)) = 0 := by
  let n : ZMod p := nonresidueMod p hp2
  have hn : ¬ IsSquare n := not_isSquare_nonresidueMod p hp2
  have hn0 : n ≠ 0 := nonresidueMod_ne_zero p hp2
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod p hp2
  have h4n : (4 : ZMod p) * n ≠ 0 := mul_ne_zero h4 hn0
  let b : ZMod p := s - t
  let c : ZMod p := n * s - t
  let d : ZMod p := (n - 1) * (4 : ZMod p)⁻¹ * s ^ 2 - (n - 1) * (4 * n)⁻¹ * t ^ 2
  let C : ZMod p := -(4 : ZMod p)⁻¹ * b ^ 2
  have hcoord0 : (fsFreqS1 p hp2 s - fsFreqS0 p hp2 t) 0 = 1 := by
    simp [fsFreqS1, fsFreqS0]
  have hcoord1 : (fsFreqS1 p hp2 s - fsFreqS0 p hp2 t) 1 = b := by
    simp [fsFreqS1, fsFreqS0, b]
  have hcoord2 : (fsFreqS1 p hp2 s - fsFreqS0 p hp2 t) 2 = c := by
    simp [fsFreqS1, fsFreqS0, c, n]
  have hcoord3 : (fsFreqS1 p hp2 s - fsFreqS0 p hp2 t) 3 = d := by
    simp [fsFreqS1, fsFreqS0, d, n]
  have hC_eq : -(4 * n)⁻¹ * c ^ 2 + d = C := by
    dsimp [b, c, d, C]
    field_simp [h4, hn0, h4n]
    ring
  have hsq1 (x : ZMod p) :
      1 * x ^ 2 + b * x = C + (x + (2 : ZMod p)⁻¹ * b) ^ 2 := by
    dsimp [C]
    field_simp [h2, h4]
    ring
  have hsq2 (y : ZMod p) :
      1 * (n * y ^ 2) + c * y + d = C + n * (y + (2 * n)⁻¹ * c) ^ 2 := by
    rw [← hC_eq]
    have h2n : (2 : ZMod p) * n ≠ 0 := mul_ne_zero h2 hn0
    field_simp [h2, h4, hn0, h2n, h4n]
    ring
  rw [fourierTransform_fergusonSothanaphanB p hp2, hcoord0, hcoord1, hcoord2, hcoord3]
  have hsum1 :
      (∑ x : ZMod p, ZMod.stdAddChar (1 * x ^ 2 + b * x)) =
        ZMod.stdAddChar C * ∑ x : ZMod p, ZMod.stdAddChar (1 * x ^ 2) := by
    calc
      (∑ x : ZMod p, ZMod.stdAddChar (1 * x ^ 2 + b * x)) =
          ∑ x : ZMod p, ZMod.stdAddChar C * ZMod.stdAddChar ((x + (2 : ZMod p)⁻¹ * b) ^ 2) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hsq1 x, AddChar.map_add_eq_mul]
      _ = ZMod.stdAddChar C *
          ∑ x : ZMod p, ZMod.stdAddChar ((x + (2 : ZMod p)⁻¹ * b) ^ 2) := by
        rw [Finset.mul_sum]
      _ = ZMod.stdAddChar C * ∑ x : ZMod p, ZMod.stdAddChar (1 * x ^ 2) := by
        congr 1
        refine Fintype.sum_equiv (Equiv.addRight ((2 : ZMod p)⁻¹ * b)) _ _ fun x ↦ ?_
        simp
  have hsum2 :
      (∑ y : ZMod p, ZMod.stdAddChar (1 * (n * y ^ 2) + c * y + d)) =
        ZMod.stdAddChar C * ∑ y : ZMod p, ZMod.stdAddChar (1 * (n * y ^ 2)) := by
    calc
      (∑ y : ZMod p, ZMod.stdAddChar (1 * (n * y ^ 2) + c * y + d)) =
          ∑ y : ZMod p,
            ZMod.stdAddChar C * ZMod.stdAddChar (n * (y + (2 * n)⁻¹ * c) ^ 2) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [hsq2 y, AddChar.map_add_eq_mul]
      _ = ZMod.stdAddChar C *
          ∑ y : ZMod p, ZMod.stdAddChar (n * (y + (2 * n)⁻¹ * c) ^ 2) := by
        rw [Finset.mul_sum]
      _ = ZMod.stdAddChar C * ∑ y : ZMod p, ZMod.stdAddChar (1 * (n * y ^ 2)) := by
        congr 1
        refine Fintype.sum_equiv (Equiv.addRight ((2 * n)⁻¹ * c)) _ _ fun y ↦ ?_
        simp
  change (∑ x : ZMod p, ZMod.stdAddChar (1 * x ^ 2 + b * x)) +
      (∑ y : ZMod p, ZMod.stdAddChar (1 * (n * y ^ 2) + c * y + d)) = 0
  rw [hsum1, hsum2, ← mul_add,
    sum_stdAddChar_sq_add_nonresidue_sq hp2 hn one_ne_zero, mul_zero]

theorem isPairwiseOrthogonalOn_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsPairwiseOrthogonalOn (fergusonSothanaphanB p hp2)
      (fergusonSothanaphanSpectrum p hp2) := by
  rw [isPairwiseOrthogonalOn_iff]
  rintro _ ⟨ρ₁, hρ₁, rfl⟩ _ ⟨ρ₂, hρ₂, rfl⟩ hne
  rw [← charH_sub]
  have hρne : ρ₁ ≠ ρ₂ := fun heq ↦ hne (congr_arg (charH p) heq)
  rcases hρ₁ with ⟨t₁, rfl⟩ | ⟨s₁, rfl⟩ <;> rcases hρ₂ with ⟨t₂, rfl⟩ | ⟨s₂, rfl⟩
  · have htne : t₁ ≠ t₂ := fun heq ↦ hρne (congr_arg (fsFreqS0 p hp2) heq)
    have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr htne
    refine fourierTransform_fergusonSothanaphanB_linear_zero p hp2 ?_ ?_ ?_
    · simp [fsFreqS0]
    · simpa [fsFreqS0] using hsub
    · simpa [fsFreqS0] using hsub
  · have hneg :
        charH p (fsFreqS0 p hp2 t₁ - fsFreqS1 p hp2 s₂) =
          -charH p (fsFreqS1 p hp2 s₂ - fsFreqS0 p hp2 t₁) := by
      rw [← charH_neg, neg_sub]
    rw [hneg, fourierTransform_setIndicator_neg,
      fourierTransform_fergusonSothanaphanB_cross_zero p hp2 s₂ t₁, star_zero]
  · exact fourierTransform_fergusonSothanaphanB_cross_zero p hp2 s₁ t₂
  · have hsne : s₁ ≠ s₂ := fun heq ↦ hρne (congr_arg (fsFreqS1 p hp2) heq)
    have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hsne
    refine fourierTransform_fergusonSothanaphanB_linear_zero p hp2 ?_ ?_ ?_
    · simp [fsFreqS1]
    · simpa [fsFreqS1] using hsub
    · have hc : (fsFreqS1 p hp2 s₁ - fsFreqS1 p hp2 s₂) 2 =
          nonresidueMod p hp2 * (s₁ - s₂) := by
        simp [fsFreqS1]; ring
      rw [hc]
      exact mul_ne_zero (nonresidueMod_ne_zero p hp2) hsub

theorem isSpectrum_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSpectrum (fergusonSothanaphanB p hp2) (fergusonSothanaphanSpectrum p hp2) := by
  rw [isSpectrum_iff]
  exact ⟨fergusonSothanaphanB_nonempty p hp2,
    by rw [ncard_fergusonSothanaphanSpectrum, ncard_fergusonSothanaphanB],
    isPairwiseOrthogonalOn_fergusonSothanaphanB p hp2⟩

/-- **Section 3 Recalled Result** (`main.tex:208`, `[nontilep]`): For every odd prime $p$, the
Ferguson–Sothanaphan set $B \subseteq \mathbb{Z}_p^4$ is spectral. -/
theorem isSpectral_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSpectral (fergusonSothanaphanB p hp2) := by
  rw [isSpectral_iff]
  exact ⟨fergusonSothanaphanSpectrum p hp2, isSpectrum_fergusonSothanaphanB p hp2⟩

/-- **Section 3 Recalled Result** (`main.tex:208`, `[nontilep]`): For every odd prime $p$, the
Ferguson–Sothanaphan set $B \subseteq \mathbb{Z}_p^4$ does not tile $\mathbb{Z}_p^4$, because
$|B| = 2p$ does not divide $|\mathbb{Z}_p^4| = p^4$. -/
theorem not_isTile_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsTile (fergusonSothanaphanB p hp2) := by
  intro htile
  have hdvd := htile.ncard_dvd_card
  rw [ncard_fergusonSothanaphanB p hp2, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card p] at hdvd
  have h2dvd : 2 ∣ p ^ 4 := dvd_trans (dvd_mul_right 2 p) hdvd
  have h2dvdp : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime hp).mp h2dvdp with h21 | h2p
  · exact absurd h21 (by decide)
  · exact hp2 h2p.symm

/-- For every odd prime $p$, the Ferguson–Sothanaphan spectral set $B \subseteq \mathbb{Z}_p^4$
pd-tiles $\mathbb{Z}_p^4$. -/
theorem pdTilesWeakly_fergusonSothanaphanB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    PdTilesWeakly (fergusonSothanaphanB p hp2) :=
  (isSpectral_fergusonSothanaphanB p hp2).pdTilesWeakly

end Papers.arxiv_2410_04948
