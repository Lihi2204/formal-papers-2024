module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2405_10898.LimitFiltration

import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Quotient Singularity $X_{5, 2}$: Toric Filtration and Topological Poincaré Series

This module formalizes Section 4, Example 4.1 (`\label{ex:1}`) of Némethi and Veys on the
$2$-dimensional cyclic quotient singularity $X_{5, 2} = \mathrm{Spec}(\mathbb{C}[\mathcal{S}])$
with reduced Weil divisor $(S, o)$ defined by $y = z = w = 0$.

## Main declarations

* `Papers.«arxiv-2405.10898».cyclicQuotientSemigroup`: the affine semigroup
  $\mathcal{S} = \sigma^\vee \cap \mathbb{Z}^2 = \{(a, b) \in \mathbb{N}^2 \mid 2b \le 5a\}$
  of integral lattice points in $\sigma^\vee = \mathbb{R}_{\ge 0}\langle (1, 0), (2, 5)\rangle$,
  its four minimal generators `genX = (1, 0)`, `genY = (1, 1)`, `genZ = (1, 2)`,
  `genW = (2, 5)` (`cyclicQuotientSemigroup_eq_closure`), the horizontal-slice normal form
  `cyclicQuotientNormalFormEquiv`, and the three syzygy relations in $\mathbb{C}[\mathcal{S}]$:
  $xz = y^2$ (`monX_mul_monZ`), $xw = yz^2$ (`monX_mul_monW`), and $yw = z^3$ (`monY_mul_monW`).
* `Papers.«arxiv-2405.10898».dualConeRayLeft`, `Papers.«arxiv-2405.10898».rayE1_0`,
  `Papers.«arxiv-2405.10898».rayE2_0`, `Papers.«arxiv-2405.10898».rayStrictS`,
  `Papers.«arxiv-2405.10898».rayE1`, `Papers.«arxiv-2405.10898».toricWeight`: the dual fan rays
  of the minimal embedded resolution $\widetilde{X}_0$ and the step-$m$ blowup $\widetilde{X}_m$,
  together with the divisorial weight $\mathrm{val}_{E_{1, m}}(t^a s^b) = a + m b$ taking values
  $1, 1 + m, 1 + 2m, 2 + 5m$ on $x, y, z, w$.
* `Papers.«arxiv-2405.10898».cyclicQuotientFiltration`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotient`,
  `Papers.«arxiv-2405.10898».mul_poincareSeriesCyclicQuotient`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X`: the filtration
  $\mathcal{F}_{I, m}(\ell)$ spanned by monomials of weight $\ge \ell$, its horizontal-slice
  generating function identity
  $$(1 - t)(1 - t^{2 + 5m}) P_{\mathcal{F}_{I, m}}(t) =
    1 + t^{1 + m} + t^{1 + 2m} + t^{2 + 3m} + t^{2 + 4m},$$
  and coefficientwise stabilization to $(1 - t)^{-1}$.
* `Papers.«arxiv-2405.10898».topologicalSeriesFractional`,
  `Papers.«arxiv-2405.10898».mul_topologicalSeriesFractional`,
  `Papers.«arxiv-2405.10898».integralExponentSubseries`,
  `Papers.«arxiv-2405.10898».specializeSEqOne`,
  `Papers.«arxiv-2405.10898».specializeSEqOne_topologicalSeriesIntegral`: the two-variable
  topological Poincaré series $Z_o(t, s)$ in fractional variables $u = t^{1/5}, v = s^{1/5}$, its
  rational expansion $(1 - u^{2 + 5m} v)(1 - u v^3) Z_o = 1$, and recovery of
  $P_{\mathcal{F}_{I, m}}(t)$ by extracting integral exponents ($5 \mid A \wedge 5 \mid B$) and
  specializing $s = 1$.

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section `\label{s:ex}`,
  Example 4.1 `\label{ex:1}`):
  * Semigroup $\mathcal{S}$, generators, and syzygies: `cyclicQuotientSemigroup`, `genX`, `genY`,
    `genZ`, `genW`, `cyclicQuotientSemigroup_eq_closure`, `monX_mul_monZ`, `monX_mul_monW`,
    `monY_mul_monW`.
  * Dual fan rays and divisorial weight: `dualConeRayLeft`, `rayE1_0`, `rayE2_0`, `rayStrictS`,
    `rayE1`, `toricWeight`.
  * Filtration $\mathcal{F}_{I, m}$ and $1$-variable Poincaré series: `cyclicQuotientFiltration`,
    `poincareSeriesCyclicQuotient`, `mul_poincareSeriesCyclicQuotient`,
    `poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X`.
  * Two-variable topological Poincaré series $Z_o(t, s)$: `topologicalSeriesFractional`,
    `mul_topologicalSeriesFractional`, `integralExponentSubseries`, `specializeSEqOne`,
    `specializeSEqOne_topologicalSeriesIntegral`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10898

/-! ### 4.1.1 Semigroup $\mathcal{S} = \sigma^\vee \cap \mathbb{Z}^2$ and Algebra -/

/-- The affine semigroup $\mathcal{S} = \sigma^\vee \cap \mathbb{Z}^2$ of integral lattice points in
the cone $\sigma^\vee = \mathbb{R}_{\ge 0}\langle (1, 0), (2, 5)\rangle$, characterized by
$2b \le 5a$ in $\mathbb{N} \times \mathbb{N}$ (`arXiv:2405.10898`, Example 4.1). -/
def cyclicQuotientSemigroup : AddSubmonoid (ℕ × ℕ) where
  carrier := {p : ℕ × ℕ | 2 * p.2 ≤ 5 * p.1}
  zero_mem' := by decide
  add_mem' {p q} hp hq := by
    change 2 * (p.2 + q.2) ≤ 5 * (p.1 + q.1)
    change 2 * p.2 ≤ 5 * p.1 at hp
    change 2 * q.2 ≤ 5 * q.1 at hq
    omega

instance instDecidableMemCyclicQuotientSemigroup (p : ℕ × ℕ) :
    Decidable (p ∈ cyclicQuotientSemigroup) :=
  inferInstanceAs (Decidable (2 * p.2 ≤ 5 * p.1))

@[simp]
theorem mem_cyclicQuotientSemigroup (p : ℕ × ℕ) :
    p ∈ cyclicQuotientSemigroup ↔ 2 * p.2 ≤ 5 * p.1 :=
  Iff.rfl

/-- Characterization of `(a, b) ∈ cyclicQuotientSemigroup` as membership in the rational cone
generated by `(1, 0)` and `(2, 5)`. -/
theorem mem_cyclicQuotientSemigroup_iff_cone (a b : ℕ) :
    (a, b) ∈ cyclicQuotientSemigroup ↔
      ∃ (u v : ℚ), 0 ≤ u ∧ 0 ≤ v ∧ (a : ℚ) = u * 1 + v * 2 ∧ (b : ℚ) = u * 0 + v * 5 := by
  rw [mem_cyclicQuotientSemigroup]
  constructor
  · intro hab
    refine ⟨((5 * a - 2 * b : ℕ) : ℚ) / 5, (b : ℚ) / 5, ?_, ?_, ?_, ?_⟩
    · positivity
    · positivity
    · have habQ : (2 * b : ℚ) ≤ 5 * a := by exact_mod_cast hab
      rw [Nat.cast_sub hab]
      push_cast
      linarith
    · ring
  · rintro ⟨u, v, hu, hv, ha, hb⟩
    have h1 : (2 * b : ℚ) ≤ 5 * a := by linarith
    exact_mod_cast h1

/-- Generator $x = (1, 0) \in \mathcal{S}$. -/
def genX : cyclicQuotientSemigroup := ⟨(1, 0), by decide⟩

/-- Generator $y = (1, 1) \in \mathcal{S}$. -/
def genY : cyclicQuotientSemigroup := ⟨(1, 1), by decide⟩

/-- Generator $z = (1, 2) \in \mathcal{S}$. -/
def genZ : cyclicQuotientSemigroup := ⟨(1, 2), by decide⟩

/-- Generator $w = (2, 5) \in \mathcal{S}$. -/
def genW : cyclicQuotientSemigroup := ⟨(2, 5), by decide⟩

/-- Minimal lattice points on the first five horizontal lines $b = 0, 1, 2, 3, 4$ of
$\sigma^\vee$: $(0, 0), (1, 1), (1, 2), (2, 3), (2, 4)$. -/
def sliceBasePoint : Fin 5 → cyclicQuotientSemigroup
  | ⟨0, _⟩ => ⟨(0, 0), by decide⟩
  | ⟨1, _⟩ => ⟨(1, 1), by decide⟩
  | ⟨2, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨3, _⟩ => ⟨(2, 3), by decide⟩
  | ⟨4, _⟩ => ⟨(2, 4), by decide⟩

@[simp]
theorem sliceBasePoint_zero : sliceBasePoint 0 = 0 := rfl

@[simp]
theorem sliceBasePoint_one : sliceBasePoint 1 = genY := rfl

@[simp]
theorem sliceBasePoint_two : sliceBasePoint 2 = genZ := rfl

theorem sliceBasePoint_three : sliceBasePoint 3 = genY + genZ := by
  ext <;> rfl

theorem sliceBasePoint_four : sliceBasePoint 4 = 2 • genZ := by
  ext <;> rfl

private lemma sliceBasePoint_fst_le (r : Fin 5) :
    5 * (sliceBasePoint r).1.1 ≤ 2 * r.1 + 4 := by
  rcases r with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · dsimp only [sliceBasePoint]; omega
  · dsimp only [sliceBasePoint]; omega
  · dsimp only [sliceBasePoint]; omega
  · dsimp only [sliceBasePoint]; omega
  · dsimp only [sliceBasePoint]; omega
  · omega

private lemma sliceBasePoint_snd (r : Fin 5) :
    (sliceBasePoint r).1.2 = r.1 := by
  rcases r with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem sliceBasePoint_mem_closure (r : Fin 5) :
    sliceBasePoint r ∈ AddSubmonoid.closure ({genX, genY, genZ, genW} :
      Set cyclicQuotientSemigroup) := by
  rcases r with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact zero_mem _
  · exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact AddSubmonoid.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact add_mem
      (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (AddSubmonoid.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · exact nsmul_mem (AddSubmonoid.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) 2
  · omega

/-- Horizontal-slice normal form bijection $\mathcal{S} \simeq \mathbb{N} \times \mathrm{Fin}\, 5
\times \mathbb{N}$, writing every lattice point in $\sigma^\vee$ uniquely as
$k \cdot (1, 0) + p_r + q \cdot (2, 5)$ with $r \in \{0, 1, 2, 3, 4\}$. -/
def cyclicQuotientNormalFormEquiv : cyclicQuotientSemigroup ≃ ℕ × Fin 5 × ℕ where
  toFun s :=
    let r : Fin 5 := ⟨s.1.2 % 5, Nat.mod_lt s.1.2 (by decide)⟩
    let q : ℕ := s.1.2 / 5
    (s.1.1 - (sliceBasePoint r).1.1 - 2 * q, r, q)
  invFun t := t.1 • genX + sliceBasePoint t.2.1 + t.2.2 • genW
  left_inv s := by
    rcases s with ⟨⟨a, b⟩, hab⟩
    change 2 * b ≤ 5 * a at hab
    have hrem : b % 5 < 5 := Nat.mod_lt b (by decide)
    have hrb := sliceBasePoint_fst_le ⟨b % 5, hrem⟩
    dsimp only at hrb
    have hbase : (sliceBasePoint ⟨b % 5, hrem⟩).1.1 + 2 * (b / 5) ≤ a := by omega
    have hr2 : (sliceBasePoint ⟨b % 5, hrem⟩).1.2 = b % 5 :=
      sliceBasePoint_snd ⟨b % 5, hrem⟩
    ext
    · change (a - (sliceBasePoint ⟨b % 5, hrem⟩).1.1 - 2 * (b / 5)) * 1 +
        (sliceBasePoint ⟨b % 5, hrem⟩).1.1 + (b / 5) * 2 = a
      omega
    · change (a - (sliceBasePoint ⟨b % 5, hrem⟩).1.1 - 2 * (b / 5)) * 0 +
        (sliceBasePoint ⟨b % 5, hrem⟩).1.2 + (b / 5) * 5 = b
      rw [hr2]
      omega
  right_inv := by
    rintro ⟨k, r, q⟩
    have hr2 : (sliceBasePoint r).1.2 = r.1 := sliceBasePoint_snd r
    have hsum2 : (k • genX + sliceBasePoint r + q • genW).1.2 = r.1 + 5 * q := by
      change k * 0 + (sliceBasePoint r).1.2 + q * 5 = r.1 + 5 * q
      rw [hr2]
      ring
    have hmod : (r.1 + 5 * q) % 5 = r.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    have hdiv : (r.1 + 5 * q) / 5 = q := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 5), Nat.div_eq_of_lt r.2, zero_add]
    have hr_eq : (⟨(k • genX + sliceBasePoint r + q • genW).1.2 % 5,
        Nat.mod_lt _ (by decide)⟩ : Fin 5) = r := by
      ext
      dsimp only
      rw [hsum2, hmod]
    ext
    · dsimp only
      rw [hr_eq]
      change k * 1 + (sliceBasePoint r).1.1 + q * 2 - (sliceBasePoint r).1.1 -
        2 * ((k • genX + sliceBasePoint r + q • genW).1.2 / 5) = k
      rw [hsum2, hdiv]
      omega
    · exact congrArg Fin.val hr_eq
    · dsimp only
      rw [hsum2, hdiv]

/-- Every element of `cyclicQuotientSemigroup` lies in the submonoid generated by
`{genX, genY, genZ, genW}`. -/
theorem mem_closure_generators (s : cyclicQuotientSemigroup) :
    s ∈ AddSubmonoid.closure ({genX, genY, genZ, genW} : Set cyclicQuotientSemigroup) := by
  rw [← cyclicQuotientNormalFormEquiv.symm_apply_apply s]
  rcases cyclicQuotientNormalFormEquiv s with ⟨k, r, q⟩
  change k • genX + sliceBasePoint r + q • genW ∈ _
  refine add_mem (add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp)) k)
    (sliceBasePoint_mem_closure r)) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) q)

/-- The four lattice points $(1, 0), (1, 1), (1, 2), (2, 5)$ generate $\mathcal{S}$
(`arXiv:2405.10898`, Example 4.1). -/
theorem cyclicQuotientSemigroup_eq_closure :
    (⊤ : AddSubmonoid cyclicQuotientSemigroup) =
      AddSubmonoid.closure ({genX, genY, genZ, genW} : Set cyclicQuotientSemigroup) :=
  le_antisymm (fun s _ ↦ mem_closure_generators s) le_top

/-- Generator monomial $x = t^{(1, 0)}$ in $\mathbb{C}[\mathcal{S}]$. -/
noncomputable def monX : AddMonoidAlgebra ℂ cyclicQuotientSemigroup :=
  AddMonoidAlgebra.single genX 1

/-- Generator monomial $y = t^{(1, 1)}$ in $\mathbb{C}[\mathcal{S}]$. -/
noncomputable def monY : AddMonoidAlgebra ℂ cyclicQuotientSemigroup :=
  AddMonoidAlgebra.single genY 1

/-- Generator monomial $z = t^{(1, 2)}$ in $\mathbb{C}[\mathcal{S}]$. -/
noncomputable def monZ : AddMonoidAlgebra ℂ cyclicQuotientSemigroup :=
  AddMonoidAlgebra.single genZ 1

/-- Generator monomial $w = t^{(2, 5)}$ in $\mathbb{C}[\mathcal{S}]$. -/
noncomputable def monW : AddMonoidAlgebra ℂ cyclicQuotientSemigroup :=
  AddMonoidAlgebra.single genW 1

/-- First syzygy relation $x z = y^2$ in $\mathbb{C}[\mathcal{S}]$
(`arXiv:2405.10898`, Example 4.1). -/
theorem monX_mul_monZ : monX * monZ = monY ^ 2 := by
  rw [monX, monZ, monY, sq, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1

/-- Second syzygy relation $x w = y z^2$ in $\mathbb{C}[\mathcal{S}]$
(`arXiv:2405.10898`, Example 4.1). -/
theorem monX_mul_monW : monX * monW = monY * monZ ^ 2 := by
  rw [monX, monW, monY, monZ, sq, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
  congr 1

/-- Third syzygy relation $y w = z^3$ in $\mathbb{C}[\mathcal{S}]$
(`arXiv:2405.10898`, Example 4.1). -/
theorem monY_mul_monW : monY * monW = monZ ^ 3 := by
  rw [monY, monW, monZ, pow_succ, sq, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
  congr 1

/-- The ideal $(y, z, w) \subset \mathbb{C}[\mathcal{S}]$ cutting out the smooth Weil divisor
$(S, o) \subset (X_{5, 2}, o)$ (`arXiv:2405.10898`, Example 4.1). -/
noncomputable def weilDivisorSIdeal : Ideal (AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :=
  Ideal.span {monY, monZ, monW}

/-! ### 4.1.2 Dual Fan Rays of $\widetilde{X}_0$ and $\widetilde{X}_m$ and Divisorial Weight -/

/-- Left boundary ray $(5, -2)$ of the dual cone
$\sigma = \mathbb{R}_{\ge 0}\langle (5, -2), (0, 1)\rangle$. -/
def dualConeRayLeft : ℤ × ℤ := (5, -2)

/-- Ray $(1, 0)$ of the exceptional divisor $E_1 = E_{1, 0}$ (self-intersection $-3$) in
$\widetilde{X}_0$. -/
def rayE1_0 : ℤ × ℤ := (1, 0)

/-- Ray $(3, -1)$ of the exceptional divisor $E_2 = E_{2, 0}$ (self-intersection $-2$) in
$\widetilde{X}_0$. -/
def rayE2_0 : ℤ × ℤ := (3, -1)

/-- Ray $(0, 1)$ of the strict transform $\widetilde{S}$ of $S$. -/
def rayStrictS : ℤ × ℤ := (0, 1)

/-- Ray $(1, m)$ of the exceptional curve $E_{1, m}$ in the $m$-step blowup $\widetilde{X}_m$
(`arXiv:2405.10898`, Example 4.1). -/
def rayE1 (m : ℕ) : ℤ × ℤ := (1, (m : ℤ))

@[simp]
theorem rayE1_zero : rayE1 0 = rayE1_0 := rfl

@[simp]
theorem rayE1_one : rayE1 1 = (1, 1) := rfl

theorem rayE1_succ (m : ℕ) : rayE1 (m + 1) = rayE1 m + rayStrictS := by
  ext <;> simp [rayE1, rayStrictS]

/-- Toric self-intersection relation $2 v_{E_{2, 0}} = v_{\mathrm{left}} + v_{E_{1, 0}}$ encoding
$E_2^2 = -2$ on $\widetilde{X}_0$. -/
theorem rayE2_selfIntersection : 2 • rayE2_0 = dualConeRayLeft + rayE1_0 := by
  decide

/-- Toric self-intersection relation $3 v_{E_{1, 0}} = v_{E_{2, 0}} + v_{\widetilde{S}}$ encoding
$E_1^2 = -3$ on $\widetilde{X}_0$. -/
theorem rayE1_selfIntersection : 3 • rayE1_0 = rayE2_0 + rayStrictS := by
  decide

/-- Unimodularity of the $2$-dimensional cone $\langle (1, m), (0, 1)\rangle$, reflecting the
transversal intersection $E_{1, m} \cap \widetilde{S} = \{C_1\}$ in $\widetilde{X}_m$. -/
theorem rayE1_strictS_unimodular (m : ℕ) :
    (rayE1 m).1 * rayStrictS.2 - (rayE1 m).2 * rayStrictS.1 = 1 := by
  simp [rayE1, rayStrictS]

/-- Divisorial weight $\mathrm{val}_{E_{1, m}}(t^{(a, b)}) = \langle (1, m), (a, b)\rangle = a + mb$
on lattice points $(a, b) \in \mathcal{S}$ (`arXiv:2405.10898`, Example 4.1). -/
def toricWeight (m : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 + m * p.2

@[simp]
theorem toricWeight_zero (m : ℕ) : toricWeight m (0, 0) = 0 := by
  simp [toricWeight]

@[simp]
theorem toricWeight_add (m : ℕ) (p q : ℕ × ℕ) :
    toricWeight m (p + q) = toricWeight m p + toricWeight m q := by
  simp only [toricWeight, Prod.fst_add, Prod.snd_add]
  ring

theorem toricWeight_nsmul (m k : ℕ) (p : ℕ × ℕ) :
    toricWeight m (k • p) = k * toricWeight m p := by
  simp only [toricWeight, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem toricWeight_eq_inner (m : ℕ) (p : ℕ × ℕ) :
    (toricWeight m p : ℤ) = (rayE1 m).1 * p.1 + (rayE1 m).2 * p.2 := by
  simp [toricWeight, rayE1]

@[simp]
theorem toricWeight_genX (m : ℕ) : toricWeight m genX.1 = 1 := by
  simp [toricWeight, genX]

@[simp]
theorem toricWeight_genY (m : ℕ) : toricWeight m genY.1 = 1 + m := by
  simp [toricWeight, genY]

@[simp]
theorem toricWeight_genZ (m : ℕ) : toricWeight m genZ.1 = 1 + 2 * m := by
  simp only [toricWeight, genZ]
  ring

@[simp]
theorem toricWeight_genW (m : ℕ) : toricWeight m genW.1 = 2 + 5 * m := by
  simp only [toricWeight, genW]
  ring

/-! ### 4.1.3 Filtration $\mathcal{F}_{I, m}(\ell)$, Horizontal Slices, and Poincaré Series -/

/-- The filtration ideal $\mathcal{F}_{I, m}(\ell) \subset \mathbb{C}[\mathcal{S}]$ spanned by
monomials $t^s$ ($s \in \mathcal{S}$) of divisorial weight $\mathrm{val}_{E_{1, m}}(t^s) \ge \ell$
(`arXiv:2405.10898`, Example 4.1). -/
noncomputable def cyclicQuotientFiltration (m ℓ : ℕ) :
    Ideal (AddMonoidAlgebra ℂ cyclicQuotientSemigroup) where
  carrier := {f | ∀ s : cyclicQuotientSemigroup, f.coeff s ≠ 0 → ℓ ≤ toricWeight m s.1}
  add_mem' {f g} hf hg s hs := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hs
    by_cases hfs : f.coeff s = 0
    · rw [hfs, zero_add] at hs
      exact hg s hs
    · exact hf s hfs
  zero_mem' s hs := by
    simp at hs
  smul_mem' c {f} hf s hs := by
    rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul] at hs
    have hex : ∃ a ∈ c.coeff.support, ∃ b ∈ f.coeff.support, a + b = s := by
      by_contra hall
      push Not at hall
      have hzero : (c.coeff.sum fun a x ↦ f.coeff.sum fun b y ↦
          if a + b = s then x * y else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
        dsimp only
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (hall a ha b hb)]
      exact hs hzero
    obtain ⟨a, _, b, hb, rfl⟩ := hex
    have hfb : ℓ ≤ toricWeight m b.1 := hf b (Finsupp.mem_support_iff.mp hb)
    change ℓ ≤ toricWeight m (a.1 + b.1)
    rw [toricWeight_add]
    omega

theorem mem_cyclicQuotientFiltration_iff (m ℓ : ℕ)
    (f : AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :
    f ∈ cyclicQuotientFiltration m ℓ ↔
      ∀ s : cyclicQuotientSemigroup, f.coeff s ≠ 0 → ℓ ≤ toricWeight m s.1 :=
  Iff.rfl

theorem single_mem_cyclicQuotientFiltration_iff (m ℓ : ℕ) (s : cyclicQuotientSemigroup)
    {c : ℂ} (hc : c ≠ 0) :
    AddMonoidAlgebra.single s c ∈ cyclicQuotientFiltration m ℓ ↔ ℓ ≤ toricWeight m s.1 := by
  rw [mem_cyclicQuotientFiltration_iff]
  constructor
  · intro h
    refine h s ?_
    simp [hc]
  · intro h s' hs'
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hs'
    split_ifs at hs' with heq
    · subst heq
      exact h
    · exact absurd rfl hs'

/-- $\mathcal{F}_{I, m}(\ell)$ is spanned over $\mathbb{C}$ by the monomials $t^s$ with
$s \in \mathcal{S}$ and $\mathrm{val}_{E_{1, m}}(t^s) \ge \ell$. -/
theorem cyclicQuotientFiltration_eq_span (m ℓ : ℕ) :
    Submodule.restrictScalars ℂ (cyclicQuotientFiltration m ℓ) =
      Submodule.span ℂ {f : AddMonoidAlgebra ℂ cyclicQuotientSemigroup |
        ∃ s : cyclicQuotientSemigroup,
          ℓ ≤ toricWeight m s.1 ∧ f = AddMonoidAlgebra.single s 1} := by
  apply le_antisymm
  · intro f hf
    rw [← AddMonoidAlgebra.sum_coeff_single f]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hsmul : AddMonoidAlgebra.single s (f.coeff s) =
        f.coeff s • AddMonoidAlgebra.single s 1 := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
    exact hf s (Finsupp.mem_support_iff.mp hs)
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨s, hs, rfl⟩
    exact (single_mem_cyclicQuotientFiltration_iff m ℓ s one_ne_zero).mpr hs

theorem cyclicQuotientFiltration_antitone (m : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    cyclicQuotientFiltration m ℓ₂ ≤ cyclicQuotientFiltration m ℓ₁ := by
  intro f hf s hs
  exact le_trans h (hf s hs)

theorem cyclicQuotientFiltration_mono_step {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ℓ : ℕ) :
    cyclicQuotientFiltration m₁ ℓ ≤ cyclicQuotientFiltration m₂ ℓ := by
  intro f hf s hs
  have h1 := hf s hs
  have h2 : toricWeight m₁ s.1 ≤ toricWeight m₂ s.1 := by
    simp only [toricWeight]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right s.1.2 hm) s.1.1
  exact le_trans h1 h2

/-- Base weights $0, 1 + m, 1 + 2m, 2 + 3m, 2 + 4m$ of the first five horizontal lines
$(0, 0), (1, 1), (1, 2), (2, 3), (2, 4)$ in $\sigma^\vee$. -/
def sliceWeight (m : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 + m
  | ⟨2, _⟩ => 1 + 2 * m
  | ⟨3, _⟩ => 2 + 3 * m
  | ⟨4, _⟩ => 2 + 4 * m

theorem toricWeight_sliceBasePoint (m : ℕ) (r : Fin 5) :
    toricWeight m (sliceBasePoint r).1 = sliceWeight m r := by
  rcases r with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · dsimp only [sliceBasePoint, sliceWeight, toricWeight]; ring
  · dsimp only [sliceBasePoint, sliceWeight, toricWeight]; ring
  · dsimp only [sliceBasePoint, sliceWeight, toricWeight]; ring
  · dsimp only [sliceBasePoint, sliceWeight, toricWeight]; ring
  · omega

theorem toricWeight_normalForm (m k : ℕ) (r : Fin 5) (q : ℕ) :
    toricWeight m (cyclicQuotientNormalFormEquiv.symm (k, r, q)).1 =
      k + sliceWeight m r + (2 + 5 * m) * q := by
  change toricWeight m (k • genX.1 + (sliceBasePoint r).1 + q • genW.1) = _
  rw [toricWeight_add, toricWeight_add, toricWeight_nsmul, toricWeight_nsmul,
    toricWeight_genX, toricWeight_sliceBasePoint, toricWeight_genW]
  ring

/-- Bounding box in $\mathbb{N} \times \mathbb{N}$ containing all semigroup elements of
`toricWeight m` equal to `ℓ`. -/
def weightBox (ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (ℓ + 1)) ×ˢ (Finset.range (5 * ℓ / 2 + 1))

private lemma mem_weightBox_of_toricWeight_eq {m ℓ : ℕ} {s : cyclicQuotientSemigroup}
    (hw : toricWeight m s.1 = ℓ) : s.1 ∈ weightBox ℓ := by
  have ha : s.1.1 ≤ ℓ := by
    simp only [toricWeight] at hw
    omega
  have hb2 : 2 * s.1.2 ≤ 5 * ℓ := by
    have hcone : 2 * s.1.2 ≤ 5 * s.1.1 := s.2
    omega
  rw [weightBox, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

/-- The finite set of semigroup elements $s \in \mathcal{S}$ with
$\mathrm{val}_{E_{1, m}}(t^s) = \ell$. -/
def weightFiber (m ℓ : ℕ) : Finset cyclicQuotientSemigroup :=
  ((weightBox ℓ).subtype (· ∈ cyclicQuotientSemigroup)).filter fun s ↦ toricWeight m s.1 = ℓ

theorem mem_weightFiber_iff (m ℓ : ℕ) (s : cyclicQuotientSemigroup) :
    s ∈ weightFiber m ℓ ↔ toricWeight m s.1 = ℓ := by
  rw [weightFiber, Finset.mem_filter, Finset.mem_subtype]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_weightBox_of_toricWeight_eq h, h⟩⟩

/-- Dimension $\dim_{\mathbb{C}} \mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$,
counting monomials in $\mathcal{S}$ of weight $\ell$. -/
def weightCount (m ℓ : ℕ) : ℕ :=
  (weightFiber m ℓ).card

/-- The Poincaré series $P_{\mathcal{F}_{I, m}}(t) = \sum_{\ell \ge 0}
\dim_{\mathbb{C}}(\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)) t^\ell$ in
`PowerSeries ℚ` (`arXiv:2405.10898`, Example 4.1). -/
noncomputable def poincareSeriesCyclicQuotient (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦ (weightCount m ℓ : ℚ)

@[simp]
theorem coeff_poincareSeriesCyclicQuotient (m ℓ : ℕ) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) = (weightCount m ℓ : ℚ) :=
  PowerSeries.coeff_mk ℓ _

/-- Helper geometric series $\sum_{q \ge 0} t^{d q}$ in `PowerSeries ℚ` for $d \ge 1$. -/
private noncomputable def strideGeomSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦ if d ∣ ℓ then 1 else 0

private lemma one_sub_X_pow_mul_strideGeomSeries {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * strideGeomSeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [strideGeomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hlt : ¬ d ≤ 0 := Nat.not_le_of_gt hd
    simp [hlt]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : d ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, sub_eq_zero]
      have hdvd : d ∣ n ↔ d ∣ n - d := by
        constructor
        · rintro ⟨c, rfl⟩
          cases c with
          | zero => simp at hn0
          | succ c =>
            refine ⟨c, ?_⟩
            rw [mul_add, mul_one, Nat.add_sub_cancel]
        · rintro ⟨c, hc⟩
          refine ⟨c + 1, ?_⟩
          rw [mul_add, mul_one, add_comm]
          omega
      by_cases h : d ∣ n
      · simp [h, hdvd.mp h]
      · simp [h, mt hdvd.mpr h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, sub_zero, ite_eq_right_iff]
      intro hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hle

private lemma weightCount_eq_sum_slices (m ℓ : ℕ) :
    (weightCount m ℓ : ℚ) =
      ∑ r : Fin 5, ∑ a ∈ Finset.range (ℓ + 1),
        if sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a then (1 : ℚ) else 0 := by
  have hcard : weightCount m ℓ =
      ∑ r : Fin 5, ((Finset.range (ℓ + 1)).filter fun a ↦
        sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a).card := by
    rw [weightCount]
    set S_rhs := Finset.univ.sigma fun r : Fin 5 ↦
      (Finset.range (ℓ + 1)).filter fun a ↦ sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a
    have hcard_rhs : S_rhs.card =
        ∑ r : Fin 5, ((Finset.range (ℓ + 1)).filter fun a ↦
          sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a).card :=
      Finset.card_sigma _ _
    rw [← hcard_rhs]
    refine Finset.card_bij (fun s _ ↦
        (⟨(cyclicQuotientNormalFormEquiv s).2.1,
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s).2.2⟩ : (_ : Fin 5) × ℕ)) ?_ ?_ ?_
    · intro s hs
      rw [mem_weightFiber_iff] at hs
      have hw : (cyclicQuotientNormalFormEquiv s).1 +
          sliceWeight m (cyclicQuotientNormalFormEquiv s).2.1 +
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s).2.2 = ℓ := by
        rw [← toricWeight_normalForm, cyclicQuotientNormalFormEquiv.symm_apply_apply, hs]
      rw [Finset.mem_sigma]
      dsimp only
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩⟩
      · omega
      · exact ⟨(cyclicQuotientNormalFormEquiv s).2.2, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [mem_weightFiber_iff] at hs₁ hs₂
      have h1 : (cyclicQuotientNormalFormEquiv s₁).2.1 =
          (cyclicQuotientNormalFormEquiv s₂).2.1 :=
        congrArg Sigma.fst heq
      have h2 : (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₁).2.2 =
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₂).2.2 :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hw1 : (cyclicQuotientNormalFormEquiv s₁).1 +
          sliceWeight m (cyclicQuotientNormalFormEquiv s₁).2.1 +
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₁).2.2 = ℓ := by
        rw [← toricWeight_normalForm, cyclicQuotientNormalFormEquiv.symm_apply_apply, hs₁]
      have hw2 : (cyclicQuotientNormalFormEquiv s₂).1 +
          sliceWeight m (cyclicQuotientNormalFormEquiv s₂).2.1 +
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₂).2.2 = ℓ := by
        rw [← toricWeight_normalForm, cyclicQuotientNormalFormEquiv.symm_apply_apply, hs₂]
      have hsw : sliceWeight m (cyclicQuotientNormalFormEquiv s₁).2.1 =
          sliceWeight m (cyclicQuotientNormalFormEquiv s₂).2.1 :=
        congrArg (sliceWeight m) h1
      have hq : (cyclicQuotientNormalFormEquiv s₁).2.2 =
          (cyclicQuotientNormalFormEquiv s₂).2.2 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 + 5 * m) h2
      have hk : (cyclicQuotientNormalFormEquiv s₁).1 =
          (cyclicQuotientNormalFormEquiv s₂).1 := by
        omega
      apply cyclicQuotientNormalFormEquiv.injective
      ext
      · exact hk
      · exact Fin.ext_iff.mp h1
      · exact hq
    · rintro ⟨r, a⟩ ha
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨_, _, hsum, q, rfl⟩ := ha
      refine ⟨cyclicQuotientNormalFormEquiv.symm
        (ℓ - sliceWeight m r - (2 + 5 * m) * q, r, q), ?_, ?_⟩
      · rw [mem_weightFiber_iff, toricWeight_normalForm]
        dsimp only at hsum
        omega
      · ext
        · dsimp only
          rw [cyclicQuotientNormalFormEquiv.apply_symm_apply]
        · refine heq_of_eq ?_
          dsimp only
          rw [cyclicQuotientNormalFormEquiv.apply_symm_apply]
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- **Exact rational generating-function identity for $P_{\mathcal{F}_{I, m}}(t)$**
(`arXiv:2405.10898`, Example 4.1):
$$(1 - t)(1 - t^{2 + 5m}) P_{\mathcal{F}_{I, m}}(t) =
  1 + t^{1 + m} + t^{1 + 2m} + t^{2 + 3m} + t^{2 + 4m}.$$ -/
theorem mul_poincareSeriesCyclicQuotient (m : ℕ) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ (2 + 5 * m)) * poincareSeriesCyclicQuotient m =
      1 + PowerSeries.X ^ (1 + m) + PowerSeries.X ^ (1 + 2 * m) +
        PowerSeries.X ^ (2 + 3 * m) + PowerSeries.X ^ (2 + 4 * m) := by
  set G₁ : PowerSeries ℚ := strideGeomSeries 1
  set G₂ : PowerSeries ℚ := strideGeomSeries (2 + 5 * m)
  set N : PowerSeries ℚ :=
    1 + PowerSeries.X ^ (1 + m) + PowerSeries.X ^ (1 + 2 * m) +
      PowerSeries.X ^ (2 + 3 * m) + PowerSeries.X ^ (2 + 4 * m)
  have hP : poincareSeriesCyclicQuotient m = G₂ * (N * G₁) := by
    ext ℓ
    rw [coeff_poincareSeriesCyclicQuotient, weightCount_eq_sum_slices,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hG₁_coeff : ∀ j, PowerSeries.coeff j G₁ = 1 := fun j ↦ by
      simp [G₁, strideGeomSeries]
    have hN_coeff : ∀ j, PowerSeries.coeff j N =
        ∑ r : Fin 5, if j = sliceWeight m r then (1 : ℚ) else 0 := by
      intro j
      simp only [N, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      rw [Fin.sum_univ_five]
      dsimp only [sliceWeight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      abel
    calc
      ∑ r : Fin 5, ∑ a ∈ Finset.range (ℓ + 1),
          (if sliceWeight m r + a ≤ ℓ ∧ 2 + 5 * m ∣ a then (1 : ℚ) else 0)
        = ∑ a ∈ Finset.range (ℓ + 1), ∑ r : Fin 5,
            (if sliceWeight m r + a ≤ ℓ ∧ 2 + 5 * m ∣ a then (1 : ℚ) else 0) :=
          Finset.sum_comm
      _ = ∑ a ∈ Finset.range (ℓ + 1),
            (if 2 + 5 * m ∣ a then (1 : ℚ) else 0) *
              (∑ r : Fin 5, if sliceWeight m r ≤ ℓ - a then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_le : a ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hdvd : 2 + 5 * m ∣ a
          · by_cases hsw : sliceWeight m r ≤ ℓ - a
            · have hsum : sliceWeight m r + a ≤ ℓ := by omega
              simp [hdvd, hsw, hsum]
            · have hsum : ¬ (sliceWeight m r + a ≤ ℓ) := by omega
              simp [hdvd, hsw, hsum]
          · simp [hdvd]
      _ = ∑ a ∈ Finset.range (ℓ + 1),
            PowerSeries.coeff a G₂ * PowerSeries.coeff (ℓ - a) (N * G₁) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hG₂a : PowerSeries.coeff a G₂ = if 2 + 5 * m ∣ a then (1 : ℚ) else 0 := by
            simp [G₂, strideGeomSeries]
          rw [hG₂a]
          congr 1
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp only [hG₁_coeff, mul_one]
          have hsum_N : ∑ j ∈ Finset.range (ℓ - a + 1), PowerSeries.coeff j N =
              ∑ r : Fin 5, if sliceWeight m r ≤ ℓ - a then (1 : ℚ) else 0 := by
            simp only [hN_coeff]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hle : sliceWeight m r ≤ ℓ - a
            · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
                absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h,
                ite_eq_left_iff.mpr fun h ↦ absurd hle h]
            · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun h ↦
                absurd (Finset.mem_range.mp h) (Nat.not_lt_of_ge (by omega)),
                ite_eq_right_iff.mpr fun h ↦ absurd h hle]
          exact hsum_N.symm
  have h1 : (1 - PowerSeries.X) * G₁ = 1 := by
    simpa [G₁] using one_sub_X_pow_mul_strideGeomSeries (d := 1) Nat.one_pos
  have h2 : (1 - PowerSeries.X ^ (2 + 5 * m)) * G₂ = 1 :=
    one_sub_X_pow_mul_strideGeomSeries (d := 2 + 5 * m) (by omega)
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ (2 + 5 * m)) * poincareSeriesCyclicQuotient m
      = ((1 - PowerSeries.X) * G₁) * ((1 - PowerSeries.X ^ (2 + 5 * m)) * G₂) * N := by
          rw [hP]
          ring
    _ = N := by rw [h1, h2, one_mul, one_mul]

/-- **Coefficientwise stabilization of $P_{\mathcal{F}_{I, m}}(t)$**: for every
$\ell \in \mathbb{N}$ and every $m \ge \ell + 1$, the $\ell$-th coefficient of
$P_{\mathcal{F}_{I, m}}(t)$ equals $1$ (`arXiv:2405.10898`, Example 4.1). -/
theorem poincareSeriesCyclicQuotient_coeff_eventually_one (ℓ m : ℕ) (hm : ℓ + 1 ≤ m) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) = 1 := by
  rw [coeff_poincareSeriesCyclicQuotient]
  have hcard1 : weightCount m ℓ = 1 := by
    rw [weightCount, Finset.card_eq_one]
    refine ⟨ℓ • genX, ?_⟩
    ext s
    rw [mem_weightFiber_iff, Finset.mem_singleton]
    constructor
    · intro hw
      have hb0 : s.1.2 = 0 := by
        by_contra hb
        have hb1 : 1 ≤ s.1.2 := Nat.one_le_iff_ne_zero.mpr hb
        simp only [toricWeight] at hw
        have hmul : m ≤ m * s.1.2 := Nat.le_mul_of_pos_right m hb1
        omega
      have ha : s.1.1 = ℓ := by
        simp only [toricWeight, hb0, mul_zero, add_zero] at hw
        exact hw
      ext
      · change s.1.1 = ℓ * 1
        omega
      · change s.1.2 = ℓ * 0
        omega
    · rintro rfl
      change toricWeight m (ℓ • genX.1) = ℓ
      rw [toricWeight_nsmul, toricWeight_genX, mul_one]
  rw [hcard1, Nat.cast_one]

/-- In `PowerSeries ℚ`, every coefficient $\ell$ of $P_{\mathcal{F}_{I, m}}(t)$ agrees with
$(1 - t)^{-1}$ for all $m \ge \ell + 1$. -/
theorem poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X (ℓ m : ℕ) (hm : ℓ + 1 ≤ m) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) =
      PowerSeries.coeff ℓ ((1 - PowerSeries.X)⁻¹ : PowerSeries ℚ) := by
  rw [poincareSeriesCyclicQuotient_coeff_eventually_one ℓ m hm]
  have hinv : ((1 - PowerSeries.X)⁻¹ : PowerSeries ℚ) = PowerSeries.mk fun _ ↦ 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one]
    · ext n
      have hpow1 : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
      rw [mul_comm, sub_mul, one_mul, map_sub, hpow1, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        simp [hn0, hge1, PowerSeries.coeff_mk]
    · simp
  rw [hinv, PowerSeries.coeff_mk]

/-! ### 4.1.4 Two-Variable Topological Poincaré Series $Z_o(t, s)$ -/

/-- Support predicate for the fractional-exponent expansion
$$Z_o(t, s) = \frac{1}{(1 - t^{(2 + 5m)/5} s^{1/5})(1 - t^{1/5} s^{3/5})}
  = \sum_{p, q \ge 0} u^{(2 + 5m)p + q} v^{p + 3q}$$
in $u = t^{1/5}$ (`MvPowerSeries.X 0`) and $v = s^{1/5}$ (`MvPowerSeries.X 1`). -/
def isTopologicalExponent (m : ℕ) (e : Fin 2 →₀ ℕ) : Prop :=
  ∃ p q : ℕ, (2 + 5 * m) * p + q = e 0 ∧ p + 3 * q = e 1

theorem isTopologicalExponent_unique {m : ℕ} {e : Fin 2 →₀ ℕ} {p₁ q₁ p₂ q₂ : ℕ}
    (h1a : (2 + 5 * m) * p₁ + q₁ = e 0) (h1b : p₁ + 3 * q₁ = e 1)
    (h2a : (2 + 5 * m) * p₂ + q₂ = e 0) (h2b : p₂ + 3 * q₂ = e 1) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have h1aZ : ((2 + 5 * (m : ℤ)) * p₁ + q₁) = e 0 := by exact_mod_cast h1a
  have h1bZ : ((p₁ : ℤ) + 3 * q₁) = e 1 := by exact_mod_cast h1b
  have h2aZ : ((2 + 5 * (m : ℤ)) * p₂ + q₂) = e 0 := by exact_mod_cast h2a
  have h2bZ : ((p₂ : ℤ) + 3 * q₂) = e 1 := by exact_mod_cast h2b
  have hpZ : (5 + 15 * (m : ℤ)) * (p₁ - p₂) = 0 := by linarith
  have hpos : (5 + 15 * (m : ℤ)) ≠ 0 := by positivity
  have hp_eq : p₁ = p₂ := by
    have : (p₁ : ℤ) - p₂ = 0 := (mul_eq_zero.mp hpZ).resolve_left hpos
    omega
  exact ⟨hp_eq, by subst hp_eq; omega⟩

/-- The two-variable topological Poincaré series $Z_o(t, s)$ in fractional variables
$u = t^{1/5}$ (`MvPowerSeries.X 0`) and $v = s^{1/5}$ (`MvPowerSeries.X 1`)
(`arXiv:2405.10898`, Example 4.1). -/
noncomputable def topologicalSeriesFractional (m : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ by classical exact if isTopologicalExponent m e then 1 else 0

theorem coeff_topologicalSeriesFractional (m : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (topologicalSeriesFractional m) =
      by classical exact if isTopologicalExponent m e then 1 else 0 :=
  MvPowerSeries.coeff_apply (topologicalSeriesFractional m) e

private noncomputable def expFactor1 (m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 + 5 * m) + Finsupp.single 1 1

private noncomputable def expFactor2 : Fin 2 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 3

private lemma monomial_expFactor1 (m : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1 =
      MvPowerSeries.monomial (expFactor1 m) 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
    one_mul, expFactor1]

private lemma monomial_expFactor2 :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * (MvPowerSeries.X 1) ^ 3 =
      MvPowerSeries.monomial expFactor2 1 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    one_mul, expFactor2]

private lemma expFactor1_zero (m : ℕ) : expFactor1 m 0 = 2 + 5 * m := by
  simp [expFactor1]

private lemma expFactor1_one (m : ℕ) : expFactor1 m 1 = 1 := by
  simp [expFactor1]

private lemma expFactor2_zero : expFactor2 0 = 1 := by
  simp [expFactor2]

private lemma expFactor2_one : expFactor2 1 = 3 := by
  simp [expFactor2]

/-- **Rational expansion of the two-variable topological Poincaré series $Z_o(t, s)$**
in $u = t^{1/5}, v = s^{1/5}$ (`arXiv:2405.10898`, Example 4.1):
$$(1 - u^{2 + 5m} v)(1 - u v^3) Z_o = 1.$$ -/
theorem mul_topologicalSeriesFractional (m : ℕ) :
    (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1) *
      (1 - MvPowerSeries.X 0 * (MvPowerSeries.X 1) ^ 3) * topologicalSeriesFractional m = 1 := by
  classical
  rw [monomial_expFactor1, monomial_expFactor2]
  let target1 : MvPowerSeries (Fin 2) ℚ :=
    fun e ↦ if 3 * e 0 = e 1 then 1 else 0
  have hstep1 : (1 - MvPowerSeries.monomial (expFactor1 m) 1) * topologicalSeriesFractional m =
      target1 := by
    apply MvPowerSeries.ext
    intro e
    rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul,
      coeff_topologicalSeriesFractional, coeff_topologicalSeriesFractional, one_mul]
    change (if isTopologicalExponent m e then 1 else 0) -
      (if expFactor1 m ≤ e then if isTopologicalExponent m (e - expFactor1 m) then 1 else 0
        else 0) = target1 e
    have hsplit : isTopologicalExponent m e ↔
        (expFactor1 m ≤ e ∧ isTopologicalExponent m (e - expFactor1 m)) ∨
          (3 * e 0 = e 1) := by
      constructor
      · rintro ⟨p, q, h0, h1⟩
        cases p with
        | zero =>
          right
          simp only [mul_zero, zero_add] at h0 h1
          omega
        | succ p' =>
          left
          rw [mul_add, mul_one] at h0
          have hle : expFactor1 m ≤ e := by
            intro i
            fin_cases i
            · change expFactor1 m 0 ≤ e 0
              rw [expFactor1_zero]
              omega
            · change expFactor1 m 1 ≤ e 1
              rw [expFactor1_one]
              omega
          refine ⟨hle, p', q, ?_, ?_⟩
          · rw [Finsupp.tsub_apply, expFactor1_zero]
            omega
          · rw [Finsupp.tsub_apply, expFactor1_one]
            omega
      · rintro (⟨hle, p', q, h0, h1⟩ | hq)
        · refine ⟨p' + 1, q, ?_, ?_⟩
          · have hle0 : expFactor1 m 0 ≤ e 0 := hle 0
            rw [Finsupp.tsub_apply, expFactor1_zero] at h0
            rw [expFactor1_zero] at hle0
            rw [mul_add, mul_one]
            omega
          · have hle1 : expFactor1 m 1 ≤ e 1 := hle 1
            rw [Finsupp.tsub_apply, expFactor1_one] at h1
            rw [expFactor1_one] at hle1
            omega
        · exact ⟨0, e 0, by ring, by omega⟩
    have hdisj : ¬ ((expFactor1 m ≤ e ∧ isTopologicalExponent m (e - expFactor1 m)) ∧
        (3 * e 0 = e 1)) := by
      rintro ⟨⟨hle, p', q', h0', h1'⟩, hq⟩
      have heq := isTopologicalExponent_unique (m := m) (e := e)
        (p₁ := p' + 1) (q₁ := q') (p₂ := 0) (q₂ := e 0)
        (by
          have hle0 : expFactor1 m 0 ≤ e 0 := hle 0
          rw [Finsupp.tsub_apply, expFactor1_zero] at h0'
          rw [expFactor1_zero] at hle0
          rw [← Nat.sub_add_cancel hle0, ← h0']
          ring)
        (by
          have hle1 : expFactor1 m 1 ≤ e 1 := hle 1
          rw [Finsupp.tsub_apply, expFactor1_one] at h1'
          rw [expFactor1_one] at hle1
          omega)
        (by ring)
        (by omega)
      exact Nat.succ_ne_zero p' heq.1
    dsimp only [target1]
    by_cases hA : expFactor1 m ≤ e ∧ isTopologicalExponent m (e - expFactor1 m)
    · have hE : isTopologicalExponent m e := hsplit.mpr (Or.inl hA)
      have hQ : ¬ (3 * e 0 = e 1) := fun hQ ↦ hdisj ⟨hA, hQ⟩
      simp [hE, hA.1, hA.2, hQ]
    · by_cases hQ : 3 * e 0 = e 1
      · have hE : isTopologicalExponent m e := hsplit.mpr (Or.inr hQ)
        by_cases hle : expFactor1 m ≤ e
        · have hnot : ¬ isTopologicalExponent m (e - expFactor1 m) := fun h ↦ hA ⟨hle, h⟩
          simp [hE, hle, hnot, hQ]
        · simp [hE, hle, hQ]
      · have hE : ¬ isTopologicalExponent m e := fun hE ↦
          (hsplit.mp hE).elim hA hQ
        by_cases hle : expFactor1 m ≤ e
        · have hnot : ¬ isTopologicalExponent m (e - expFactor1 m) := fun h ↦ hA ⟨hle, h⟩
          simp [hE, hle, hnot, hQ]
        · simp [hE, hle, hQ]
  have hcomm : (1 - MvPowerSeries.monomial (expFactor1 m) 1) *
      (1 - MvPowerSeries.monomial expFactor2 1) * topologicalSeriesFractional m =
      (1 - MvPowerSeries.monomial expFactor2 1) *
        ((1 - MvPowerSeries.monomial (expFactor1 m) 1) * topologicalSeriesFractional m) := by
    ring
  rw [hcomm, hstep1]
  apply MvPowerSeries.ext
  intro e
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_one, one_mul]
  dsimp only [target1]
  by_cases he0 : e = 0
  · subst he0
    have hnot : ¬ expFactor2 ≤ (0 : Fin 2 →₀ ℕ) := by
      intro hle
      have h0 : expFactor2 0 ≤ (0 : Fin 2 →₀ ℕ) 0 := hle 0
      rw [expFactor2_zero] at h0
      simp at h0
    simp [hnot]
  · simp only [he0, ↓reduceIte]
    by_cases hQ : 3 * e 0 = e 1
    · have h0_pos : 0 < e 0 := by
        by_contra h0
        apply he0
        ext i
        fin_cases i <;> simp <;> omega
      have hle : expFactor2 ≤ e := by
        intro i
        fin_cases i
        · change expFactor2 0 ≤ e 0
          rw [expFactor2_zero]
          omega
        · change expFactor2 1 ≤ e 1
          rw [expFactor2_one]
          omega
      have hsub : 3 * (e 0 - expFactor2 0) = e 1 - expFactor2 1 := by
        rw [expFactor2_zero, expFactor2_one]
        omega
      simp [hQ, hle, hsub]
    · by_cases hle : expFactor2 ≤ e
      · have hsub : ¬ (3 * (e 0 - expFactor2 0) = e 1 - expFactor2 1) := by
          have hle0 : expFactor2 0 ≤ e 0 := hle 0
          have hle1 : expFactor2 1 ≤ e 1 := hle 1
          rw [expFactor2_zero] at hle0
          rw [expFactor2_one] at hle1
          rw [expFactor2_zero, expFactor2_one]
          omega
        simp [hQ, hle, hsub]
      · simp [hQ, hle]

/-- Cleared-denominator polynomial identity corresponding to the second line of the displayed
formula for $Z_o(t, s)$ (`arXiv:2405.10898`, Example 4.1):
$$(1 - (u^{2+5m} v)^5)(1 - (u v^3)^5) Z_o =
  \Big(\sum_{i=0}^4 (u^{2+5m} v)^i\Big)\Big(\sum_{j=0}^4 (u v^3)^j\Big).$$ -/
theorem mul_topologicalSeriesFractional_cleared (m : ℕ) :
    (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (5 * (2 + 5 * m)) *
        (MvPowerSeries.X 1) ^ 5) *
      (1 - (MvPowerSeries.X 0) ^ 5 * (MvPowerSeries.X 1) ^ 15) *
      topologicalSeriesFractional m =
    (∑ i ∈ Finset.range 5,
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1) ^ i) *
      (∑ j ∈ Finset.range 5, (MvPowerSeries.X 0 * (MvPowerSeries.X 1) ^ 3) ^ j) := by
  set α : MvPowerSeries (Fin 2) ℚ :=
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1
  set β : MvPowerSeries (Fin 2) ℚ :=
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * (MvPowerSeries.X 1) ^ 3
  have hα5 : α ^ 5 =
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (5 * (2 + 5 * m)) *
        (MvPowerSeries.X 1) ^ 5 := by
    simp only [α, mul_pow, ← pow_mul, mul_comm (2 + 5 * m) 5]
  have hβ5 : β ^ 5 =
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 5 * (MvPowerSeries.X 1) ^ 15 := by
    simp only [β, mul_pow, ← pow_mul]
  have hg1 : (1 - α) * (∑ i ∈ Finset.range 5, α ^ i) = 1 - α ^ 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hg2 : (1 - β) * (∑ j ∈ Finset.range 5, β ^ j) = 1 - β ^ 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  rw [← hα5, ← hβ5, ← hg1, ← hg2]
  calc
    (1 - α) * (∑ i ∈ Finset.range 5, α ^ i) * ((1 - β) * (∑ j ∈ Finset.range 5, β ^ j)) *
        topologicalSeriesFractional m
      = ((1 - α) * (1 - β) * topologicalSeriesFractional m) *
          ((∑ i ∈ Finset.range 5, α ^ i) * (∑ j ∈ Finset.range 5, β ^ j)) := by ring
    _ = 1 * ((∑ i ∈ Finset.range 5, α ^ i) * (∑ j ∈ Finset.range 5, β ^ j)) := by
          rw [mul_topologicalSeriesFractional]
    _ = (∑ i ∈ Finset.range 5, α ^ i) * (∑ j ∈ Finset.range 5, β ^ j) := one_mul _

/-- Step 1 of the topological-to-analytic specialization (`arXiv:2405.10898`, Example 4.1):
extracting the subseries $Z(t, s)$ of monomials $t^{A/5} s^{B/5}$ with integral exponents
($5 \mid A$ and $5 \mid B$), written in integral variables $t = u^5$ and $s = v^5$. -/
noncomputable def integralExponentSubseries (Z : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ MvPowerSeries.coeff (Finsupp.single 0 (5 * e 0) + Finsupp.single 1 (5 * e 1)) Z

/-- The integral-exponent subseries $Z(t, s)$ of $Z_o(t, s)$. -/
noncomputable def topologicalSeriesIntegral (m : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  integralExponentSubseries (topologicalSeriesFractional m)

/-- Characterization of the integral-exponent condition `isTopologicalExponent m (5 * ℓ, 5 * j)`
in terms of lattice points in `cyclicQuotientSemigroup`: a pair `(p, q)` satisfies
`(2 + 5 * m) * p + q = 5 * ℓ` and `p + 3 * q = 5 * j` if and only if
`s = ⟨(a, p), ...⟩ ∈ cyclicQuotientSemigroup` has `toricWeight m s.1 = ℓ` and
`j = 3 * a - p`. -/
theorem isTopologicalExponent_five_mul_iff (m ℓ j : ℕ) :
    isTopologicalExponent m (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j)) ↔
      ∃ s : cyclicQuotientSemigroup, toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j := by
  have he0 : (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j) : Fin 2 →₀ ℕ) 0 = 5 * ℓ := by
    simp
  have he1 : (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j) : Fin 2 →₀ ℕ) 1 = 5 * j := by
    simp
  rw [isTopologicalExponent, he0, he1]
  constructor
  · rintro ⟨p, q, h0, h1⟩
    have h0Z : (2 + 5 * (m : ℤ)) * p + q = 5 * ℓ := by exact_mod_cast h0
    have h1Z : (p : ℤ) + 3 * q = 5 * j := by exact_mod_cast h1
    have hdiv5 : 5 ∣ 2 * p + q := by
      have h5Z : (2 * (p : ℤ) + q) = 5 * ((ℓ : ℤ) - m * p) := by linarith
      have hge : 0 ≤ (ℓ : ℤ) - m * p := by linarith
      refine ⟨((ℓ : ℤ) - m * p).toNat, ?_⟩
      have hnat : ((ℓ : ℤ) - m * p).toNat = (ℓ : ℤ) - m * p := Int.toNat_of_nonneg hge
      omega
    set a := (2 * p + q) / 5
    have ha5 : 5 * a = 2 * p + q := Nat.mul_div_cancel' hdiv5
    have hcone : 2 * p ≤ 5 * a := by omega
    refine ⟨⟨(a, p), hcone⟩, ?_, ?_⟩
    · simp only [toricWeight]
      have ha5Z : 5 * (a : ℤ) = 2 * p + q := by exact_mod_cast ha5
      have hwZ : (a : ℤ) + m * p = ℓ := by linarith
      exact_mod_cast hwZ
    · dsimp only
      omega
  · rintro ⟨⟨⟨a, b⟩, hcone⟩, hw, hj⟩
    change 2 * b ≤ 5 * a at hcone
    simp only [toricWeight] at hw
    dsimp only at hj
    have hwZ : (a : ℤ) + m * b = ℓ := by exact_mod_cast hw
    refine ⟨b, 5 * a - 2 * b, ?_, ?_⟩
    · have hsubZ : ((5 * a - 2 * b : ℕ) : ℤ) = 5 * a - 2 * b := by
        rw [Nat.cast_sub hcone]; push_cast; ring
      have h0Z : (2 + 5 * (m : ℤ)) * b + ((5 * a - 2 * b : ℕ) : ℤ) = 5 * ℓ := by linarith
      exact_mod_cast h0Z
    · omega

/-- Every nonzero coefficient of $Z(t, s)$ at $t^\ell s^j$ satisfies $j \le 3\ell$. -/
theorem topologicalSeriesIntegral_coeff_eq_zero_of_lt (m ℓ j : ℕ) (hj : 3 * ℓ < j) :
    MvPowerSeries.coeff (Finsupp.single 0 ℓ + Finsupp.single 1 j)
      (topologicalSeriesIntegral m) = 0 := by
  classical
  have h5_0 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = 5 * ℓ := by simp
  have h5_1 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = 5 * j := by simp
  change MvPowerSeries.coeff
    (Finsupp.single 0 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) +
      Finsupp.single 1 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1))
    (topologicalSeriesFractional m) = 0
  rw [h5_0, h5_1, coeff_topologicalSeriesFractional, ite_eq_right_iff]
  intro hex
  obtain ⟨⟨⟨a, b⟩, hcone⟩, hw, hj_eq⟩ := (isTopologicalExponent_five_mul_iff m ℓ j).mp hex
  change 2 * b ≤ 5 * a at hcone
  simp only [toricWeight] at hw
  dsimp only at hj_eq
  omega

/-- Step 2 of the topological-to-analytic specialization (`arXiv:2405.10898`, Example 4.1):
substituting $s = 1$ into a two-variable series supported on $j \le 3\ell$. -/
noncomputable def specializeSEqOne (Z : MvPowerSeries (Fin 2) ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦
    ∑ j ∈ Finset.range (3 * ℓ + 1),
      MvPowerSeries.coeff (Finsupp.single 0 ℓ + Finsupp.single 1 j) Z

/-- **Recovery of $P_{\mathcal{F}_{I, m}}(t)$ from $Z_o(t, s)$** (`arXiv:2405.10898`, Example 4.1):
extracting the integral-exponent subseries $Z(t, s)$ of $Z_o(t, s)$ and specializing $s = 1$
yields $P_{\mathcal{F}_{I, m}}(t)$. -/
theorem specializeSEqOne_topologicalSeriesIntegral (m : ℕ) :
    specializeSEqOne (topologicalSeriesIntegral m) = poincareSeriesCyclicQuotient m := by
  classical
  ext ℓ
  rw [specializeSEqOne, PowerSeries.coeff_mk, coeff_poincareSeriesCyclicQuotient, weightCount]
  have hsum_card :
      (∑ j ∈ Finset.range (3 * ℓ + 1),
        MvPowerSeries.coeff (Finsupp.single 0 ℓ + Finsupp.single 1 j)
          (topologicalSeriesIntegral m)) =
      (((Finset.range (3 * ℓ + 1)).filter fun j ↦
        isTopologicalExponent m
          (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j))).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h5_0 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = 5 * ℓ := by simp
    have h5_1 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = 5 * j := by simp
    change MvPowerSeries.coeff
      (Finsupp.single 0 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) +
        Finsupp.single 1 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1))
      (topologicalSeriesFractional m) = _
    rw [h5_0, h5_1, coeff_topologicalSeriesFractional]
    split_ifs <;> simp
  rw [hsum_card]
  congr 1
  refine Finset.card_bij (fun j _ ↦
      have hex : ∃ s : cyclicQuotientSemigroup,
          toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j :=
        (isTopologicalExponent_five_mul_iff m ℓ j).mp
          (by
            rename_i hj
            exact (Finset.mem_filter.mp hj).2)
      Classical.choose hex) ?_ ?_ ?_
  · intro j hj
    have hex : ∃ s : cyclicQuotientSemigroup,
        toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j :=
      (isTopologicalExponent_five_mul_iff m ℓ j).mp (Finset.mem_filter.mp hj).2
    rw [mem_weightFiber_iff]
    exact (Classical.choose_spec hex).1
  · intro j₁ hj₁ j₂ hj₂ heq
    have hex₁ : ∃ s : cyclicQuotientSemigroup,
        toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j₁ :=
      (isTopologicalExponent_five_mul_iff m ℓ j₁).mp (Finset.mem_filter.mp hj₁).2
    have hex₂ : ∃ s : cyclicQuotientSemigroup,
        toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j₂ :=
      (isTopologicalExponent_five_mul_iff m ℓ j₂).mp (Finset.mem_filter.mp hj₂).2
    have h1 := (Classical.choose_spec hex₁).2
    have h2 := (Classical.choose_spec hex₂).2
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro s hs
    rw [mem_weightFiber_iff] at hs
    have hj_bound : 3 * s.1.1 - s.1.2 < 3 * ℓ + 1 := by
      simp only [toricWeight] at hs
      omega
    refine ⟨3 * s.1.1 - s.1.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_bound, ?_⟩, ?_⟩
    · exact (isTopologicalExponent_five_mul_iff m ℓ (3 * s.1.1 - s.1.2)).mpr ⟨s, hs, rfl⟩
    · set j := 3 * s.1.1 - s.1.2
      have hex : ∃ s' : cyclicQuotientSemigroup,
          toricWeight m s'.1 = ℓ ∧ 3 * s'.1.1 - s'.1.2 = j :=
        (isTopologicalExponent_five_mul_iff m ℓ j).mp
          ((isTopologicalExponent_five_mul_iff m ℓ j).mpr ⟨s, hs, rfl⟩)
      set s' := Classical.choose hex
      have hs'w : toricWeight m s'.1 = ℓ := (Classical.choose_spec hex).1
      have hs'j : 3 * s'.1.1 - s'.1.2 = j := (Classical.choose_spec hex).2
      have hcone : 2 * s.1.2 ≤ 5 * s.1.1 := s.2
      have hcone' : 2 * s'.1.2 ≤ 5 * s'.1.1 := s'.2
      simp only [toricWeight] at hs hs'w
      have hwZ : (s.1.1 : ℤ) + m * s.1.2 = (s'.1.1 : ℤ) + m * s'.1.2 := by
        exact_mod_cast hs.trans hs'w.symm
      have hjZ : 3 * (s.1.1 : ℤ) - s.1.2 = 3 * (s'.1.1 : ℤ) - s'.1.2 := by omega
      have hb_eq : s.1.2 = s'.1.2 := by
        have hmul : (1 + 3 * (m : ℤ)) * (s.1.2 - s'.1.2) = 0 := by linarith
        have hpos : (1 + 3 * (m : ℤ)) ≠ 0 := by positivity
        have : (s.1.2 : ℤ) - s'.1.2 = 0 := (mul_eq_zero.mp hmul).resolve_left hpos
        omega
      ext
      · omega
      · exact hb_eq.symm

private lemma one_le_weightCount (m n : ℕ) : 1 ≤ weightCount m n := by
  have hmem : n • genX ∈ weightFiber m n := by
    rw [mem_weightFiber_iff]
    change toricWeight m (n • genX.1) = n
    rw [toricWeight_nsmul, toricWeight_genX, mul_one]
  exact Finset.one_le_card.mpr ⟨n • genX, hmem⟩

/-- **Counterexample to omitting $t^\ell$ in Definition 3.1** (`arXiv:2405.10898`,
`main.tex`, lines 826 and 828): on the cyclic quotient singularity
$X_{5, 2} = \mathrm{Spec}(\mathbb{C}[\mathcal{S}])$ of Example 4.1, for every blowup stage
$m \in \mathbb{N}$ and every degree $\ell \in \mathbb{N}$,
$\dim_{\mathbb{C}}(\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)) \ge 1$, so the
unweighted sum $\sum_{\ell \in \mathbb{Z}} \dim_{\mathbb{C}}(\mathcal{F}_{I, m}(\ell) /
\mathcal{F}_{I, m}(\ell + 1))$ without the monomial factor $t^\ell$ fails to be summable. -/
theorem unweighted_poincare_sum_not_summable_cyclicQuotient (m : ℕ) :
    ¬ Summable (fun ℓ : ℤ ↦ (weightCount m ℓ.toNat : ℝ)) := by
  intro hsum
  have hnat : Summable (fun n : ℕ ↦ (weightCount m (n : ℤ).toNat : ℝ)) :=
    hsum.comp_injective Nat.cast_injective
  have htend := hnat.tendsto_atTop_zero
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ (weightCount m (n : ℤ).toNat : ℝ) := by
    intro n
    rw [Int.toNat_natCast]
    exact Nat.one_le_cast.mpr (one_le_weightCount m n)
  have hlim_ge : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hge1)
  norm_num at hlim_ge

end Papers.arxiv_2405_10898
