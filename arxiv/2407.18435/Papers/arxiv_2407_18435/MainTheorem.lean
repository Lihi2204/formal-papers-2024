module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kazuki Sato, "Automorphism Group of the Holomorph of a Cyclic Group",
   arXiv:2407.18435 (v1), https://arxiv.org/abs/2407.18435,
   Mathematical Proceedings of the Royal Irish Academy 124A (2024), no. 2, 47-52,
   DOI: 10.1353/mpr.2024.a934189. Original paper copyright (c) 2024 Kazuki Sato, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_18435.GeneratorRigidity

import PaperLib.GroupTheory.Automorphism.CyclicQuotientExtension
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Group

/-!
# Automorphism Group of the Holomorph of a Cyclic Group of Order $2 p^e$

This module formalizes the second half of Section 3 (Propositions 3.5–3.7 and Theorem 3.8) and
the main theorem (Theorem 1.1) of Kazuki Sato, *Automorphism group of the holomorph of a cyclic
group* (`arXiv:2407.18435v1`), building on `Papers.arxiv_2407_18435.GeneratorRigidity` and
`PaperLib.GroupTheory.Automorphism.CyclicQuotientExtension`.

Let $p$ be an odd prime, let $e > 0$ be a positive integer, and set $n = 2 p^e$. Let $C$ be a
cyclic group of order $n$ with holomorph $G = \mathrm{Hol}(C) = C \rtimes \mathrm{Aut}(C)$:

1. **The explicit isomorphism $\psi : \mathrm{Aut}(G) \xrightarrow{\sim} G$**:
   - `Holomorph.autToHolomorphFun` ($\psi$): maps $\alpha \in \mathrm{Aut}(G)$ to
     $\tilde{x}^c \tilde{y}^j \in G$, where $\alpha(\tilde{x}) = \mathrm{inl}(y^j(x))$ and
     $\alpha(\tilde{y}) = \tilde{x}^c \tilde{y}$.
   - `Holomorph.autToHolomorphFun_mul` / `Holomorph.autToHolomorphHom`
     (Proposition 3.5, `\label{gphom}`): $\psi$ is a group homomorphism.
   - `Holomorph.autToHolomorphHom_injective` (Proposition 3.6, `\label{inj}`): $\psi$ is injective.
   - `Holomorph.autToHolomorphHom_surjective` (Proposition 3.7, `\label{surj}`): $\psi$ is
     surjective (via `MulEquiv.existsUnique_extend_of_cyclic_quotient`, corresponding to
     Section 2.1, `\label{Is335}`).
   - `Holomorph.autToHolomorphMulEquiv` (Theorem 3.8, `\label{main}`): $\psi$ is a group
     isomorphism $\mathrm{Aut}(G) \simeq^* G$.
2. **Generator-free and concrete main theorems (Theorem 1.1, `\label{intromain}`)**:
   - `Holomorph.exists_generator_pair_of_card_eq_two_mul_prime_pow`: every cyclic group $C$ of
     order $2 p^e$ admits generators $x \in C$, $y \in \mathrm{Aut}(C)$, and an integer $k$ with
     $1 < k < 2 p^e$, $\gcd(k, 2 p^e) = 1$, and $y(x) = x^k$.
   - `Holomorph.mulEquivAutOfCardEqTwoMulPrimePow` and
     `Holomorph.nonempty_mulEquiv_aut_of_card_eq_two_mul_prime_pow`: for every cyclic group $C$ of
     order $n = 2 p^e$ ($p$ an odd prime, $e > 0$), there is a group isomorphism
     $\mathrm{Hol}(C) \simeq^* \mathrm{Aut}(\mathrm{Hol}(C))$.
   - `Holomorph.mulEquivAutMultiplicativeZModTwoMulPrimePow`: concrete specialization to
     $C_n = \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$, together with an intended-domain
     benchmark check at $p = 3, e = 1$ ($n = 6$, $|\mathrm{Hol}(C_6)| = 12$,
     $Z(\mathrm{Hol}(C_6)) \neq \bot$).

## Main declarations

- `Holomorph.existsUnique_psi_components`, `Holomorph.autToHolomorphFun`,
  `Holomorph.autToHolomorphFun_eq_of_apply`, `Holomorph.autToHolomorphFun_spec`: definition and
  specification of $\psi : \mathrm{Aut}(G) \to G$.
- `Holomorph.autToHolomorphFun_mul`, `Holomorph.autToHolomorphHom`: Proposition 3.5
  (`\label{gphom}`).
- `Holomorph.autToHolomorphHom_injective`: Proposition 3.6 (`\label{inj}`).
- `Holomorph.autToHolomorphHom_surjective`: Proposition 3.7 (`\label{surj}`).
- `Holomorph.autToHolomorphMulEquiv`: Theorem 3.8 (`\label{main}`).
- `Holomorph.exists_generator_pair_of_card_eq_two_mul_prime_pow`: existence of $(x, y, k)$ for any
  cyclic group of order $2 p^e$.
- `Holomorph.mulEquivAutOfCardEqTwoMulPrimePow`,
  `Holomorph.nonempty_mulEquiv_aut_of_card_eq_two_mul_prime_pow`,
  `Holomorph.mulEquivAutMultiplicativeZModTwoMulPrimePow`: Theorem 1.1 (`\label{intromain}`).
- `Holomorph.holomorph_zmod_six_benchmark`: intended-domain non-vacuity and non-completeness check
  on $C_6$ ($p = 3, e = 1$).

## Source correspondence

- `main.tex` (`arXiv:2407.18435v1`):
  - `\label{intromain}` (Theorem 1.1): `Holomorph.mulEquivAutOfCardEqTwoMulPrimePow`,
    `Holomorph.nonempty_mulEquiv_aut_of_card_eq_two_mul_prime_pow`,
    `Holomorph.mulEquivAutMultiplicativeZModTwoMulPrimePow`.
  - `\label{Is335}` (Theorem 2.1, applied in `\label{surj}`):
    `MulEquiv.existsUnique_extend_of_cyclic_quotient`.
  - `\label{gphom}` (Proposition 3.5): `Holomorph.autToHolomorphFun_mul`,
    `Holomorph.autToHolomorphHom`.
  - `\label{inj}` (Proposition 3.6): `Holomorph.autToHolomorphHom_injective`.
  - `\label{surj}` (Proposition 3.7): `Holomorph.autToHolomorphHom_surjective`.
  - `\label{main}` (Theorem 3.8): `Holomorph.autToHolomorphMulEquiv`.
-/

public section

namespace Papers.arxiv_2407_18435

namespace Holomorph

section MainConstruction

variable {C : Type*} [Group C] {p e : ℕ}

private lemma two_mul_prime_pow_pos (hp : p.Prime) : 0 < 2 * p ^ e :=
  Nat.mul_pos (by decide) (pow_pos hp.pos e)

private lemma six_le_two_mul_prime_pow (hp : p.Prime) (hodd : Odd p) (he : 0 < e) :
    6 ≤ 2 * p ^ e := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨m, rfl⟩
    omega
  have hpe : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow he.ne' p)
  omega

/-! ### Construction and Properties of `ψ : Aut(Hol(C)) → Hol(C)` -/

/-- Let `p` be an odd prime, `e > 0`, and `C` a group of cardinality `2 * p ^ e` with generators
`x ∈ C` and `y ∈ Aut(C)` satisfying `y x = x ^ k`, where `k` is an integer coprime to `2 * p ^ e`
with `1 < k < 2 * p ^ e`. For every `α ∈ Aut(Hol(C))`, there exists a unique element
`w ∈ Holomorph C` of the form `(inl x) ^ c * (inr y) ^ j` such that
`α (inl x) = inl ((y ^ j) x)` and `α (inr y) = (inl x) ^ c * inr y`. -/
theorem existsUnique_psi_components
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) :
    ∃! w : Holomorph C, ∃ c j : ℤ,
      α (SemidirectProduct.inl x) = SemidirectProduct.inl ((y ^ j) x) ∧
      α (SemidirectProduct.inr y) = (SemidirectProduct.inl x) ^ c * SemidirectProduct.inr y ∧
      w = (SemidirectProduct.inl x) ^ c * (SemidirectProduct.inr y) ^ j := by
  rcases (aut_inl_gen_eq_zpow hp hodd he hcard hx hy hk hk_gt hk_lt hyx α).2 with ⟨j, hj⟩
  rcases aut_inr_gen_eq_inl_zpow_mul hp hodd he hcard hx hy hk hk_gt hk_lt hyx α with ⟨c, hc⟩
  refine ⟨(SemidirectProduct.inl x) ^ c * (SemidirectProduct.inr y) ^ j,
    ⟨c, j, hj, hc, rfl⟩, ?_⟩
  rintro w' ⟨c', j', hj', hc', rfl⟩
  have hxc : (SemidirectProduct.inl x : Holomorph C) ^ c' = (SemidirectProduct.inl x) ^ c :=
    mul_right_cancel (hc'.symm.trans hc)
  have hyj : y ^ j' = y ^ j := by
    have hx_eq : (y ^ j') x = (y ^ j) x :=
      SemidirectProduct.inl_injective (hj'.symm.trans hj)
    ext z
    have hmem : z ∈ Subgroup.zpowers x := hx ▸ Subgroup.mem_top z
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨r, rfl⟩
    rw [map_zpow, map_zpow, hx_eq]
  have hinr_yj : (SemidirectProduct.inr y : Holomorph C) ^ j' = (SemidirectProduct.inr y) ^ j := by
    rw [← map_zpow, ← map_zpow, hyj]
  rw [hxc, hinr_yj]

/-- Given an odd prime `p`, `e > 0`, and a group `C` of cardinality `2 * p ^ e` with generators
`x ∈ C` and `y ∈ Aut(C)` satisfying `y x = x ^ k` (`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`),
`autToHolomorphFun` maps `α ∈ Aut(Hol(C))` to the unique element `(inl x) ^ c * (inr y) ^ j` in
`Holomorph C` satisfying `α (inl x) = inl ((y ^ j) x)` and `α (inr y) = (inl x) ^ c * inr y`. -/
noncomputable def autToHolomorphFun
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) : Holomorph C :=
  (existsUnique_psi_components hp hodd he hcard hx hy hk hk_gt hk_lt hyx α).exists.choose

/-- Defining specification of `autToHolomorphFun`: for an odd prime `p`, `e > 0`, a group `C` of
cardinality `2 * p ^ e`, and generators `x ∈ C` and `y ∈ Aut(C)` with `y x = x ^ k`
(`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`), if `α (inl x) = inl ((y ^ j) x)` and
`α (inr y) = (inl x) ^ c * inr y`, then `autToHolomorphFun` evaluates on `α` to
`(inl x) ^ c * (inr y) ^ j`. -/
theorem autToHolomorphFun_eq_of_apply
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) {c j : ℤ}
    (hj : α (SemidirectProduct.inl x) = SemidirectProduct.inl ((y ^ j) x))
    (hc : α (SemidirectProduct.inr y) = (SemidirectProduct.inl x) ^ c * SemidirectProduct.inr y) :
    autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α =
      (SemidirectProduct.inl x) ^ c * (SemidirectProduct.inr y) ^ j := by
  have hu := existsUnique_psi_components hp hodd he hcard hx hy hk hk_gt hk_lt hyx α
  exact hu.unique hu.exists.choose_spec ⟨c, j, hj, hc, rfl⟩

/-- Existential specification of `autToHolomorphFun`: for an odd prime `p`, `e > 0`, a group `C`
of cardinality `2 * p ^ e`, and generators `x ∈ C` and `y ∈ Aut(C)` with `y x = x ^ k`
(`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`), every `α ∈ Aut(Hol(C))` admits integers `c, j`
such that `α (inl x) = inl ((y ^ j) x)`, `α (inr y) = (inl x) ^ c * inr y`, and
`autToHolomorphFun` maps `α` to `(inl x) ^ c * (inr y) ^ j`. -/
theorem autToHolomorphFun_spec
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) :
    ∃ c j : ℤ,
      α (SemidirectProduct.inl x) = SemidirectProduct.inl ((y ^ j) x) ∧
      α (SemidirectProduct.inr y) = (SemidirectProduct.inl x) ^ c * SemidirectProduct.inr y ∧
      autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α =
        (SemidirectProduct.inl x) ^ c * (SemidirectProduct.inr y) ^ j :=
  (existsUnique_psi_components hp hodd he hcard hx hy hk hk_gt hk_lt hyx α).exists.choose_spec

@[simp]
theorem autToHolomorphFun_one
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k) :
    autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx 1 = 1 := by
  have h := autToHolomorphFun_eq_of_apply hp hodd he hcard hx hy hk hk_gt hk_lt hyx 1
    (c := 0) (j := 0) (by simp) (by simp)
  simpa using h

/-- For an odd prime `p`, `e > 0`, a group `C` of cardinality `2 * p ^ e`, and generators `x ∈ C`
and `y ∈ Aut(C)` satisfying `y x = x ^ k` (`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`), the map
`autToHolomorphFun : Aut(Hol(C)) → Hol(C)` preserves multiplication for all `α, β ∈ Aut(Hol(C))`. -/
theorem autToHolomorphFun_mul
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α β : MulAut (Holomorph C)) :
    autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx (α * β) =
      autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α *
        autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx β := by
  have : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  let : CommGroup C := IsCyclic.commGroup
  rcases autToHolomorphFun_spec hp hodd he hcard hx hy hk hk_gt hk_lt hyx α with
    ⟨c, j, hαx, hαy, hψα⟩
  rcases autToHolomorphFun_spec hp hodd he hcard hx hy hk hk_gt hk_lt hyx β with
    ⟨d, m, hβx, hβy, hψβ⟩
  have hα_on_inl : ∀ g : C, α (SemidirectProduct.inl g) = SemidirectProduct.inl ((y ^ j) g) := by
    intro g
    have hmem : g ∈ Subgroup.zpowers x := hx ▸ Subgroup.mem_top g
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨r, rfl⟩
    rw [map_zpow, map_zpow, hαx, ← map_zpow, ← map_zpow]
  have hαβ_x : (α * β) (SemidirectProduct.inl x) = SemidirectProduct.inl ((y ^ (j + m)) x) := by
    rw [MulAut.mul_apply, hβx, hα_on_inl, zpow_add, MulAut.mul_apply]
  have hmem_comb : (y ^ j) (x ^ d) * x ^ c ∈ Subgroup.zpowers x := hx ▸ Subgroup.mem_top _
  rcases Subgroup.mem_zpowers_iff.mp hmem_comb with ⟨s, hs⟩
  have hαβ_y : (α * β) (SemidirectProduct.inr y) =
      (SemidirectProduct.inl x) ^ s * SemidirectProduct.inr y := by
    rw [MulAut.mul_apply, hβy, map_mul, map_zpow, hαx, hαy, ← map_zpow,
      ← map_zpow (y ^ j) x d, ← mul_assoc, ← map_zpow, ← map_mul, ← hs, map_zpow]
  have hψαβ := autToHolomorphFun_eq_of_apply hp hodd he hcard hx hy hk hk_gt hk_lt hyx (α * β)
    hαβ_x hαβ_y
  rw [hψαβ, hψα, hψβ]
  calc
    (SemidirectProduct.inl x : Holomorph C) ^ s * (SemidirectProduct.inr y) ^ (j + m)
        = SemidirectProduct.inl (x ^ s) * SemidirectProduct.inr (y ^ (j + m)) := by
            rw [← map_zpow, ← map_zpow]
    _ = SemidirectProduct.inl (x ^ c) * SemidirectProduct.inr (y ^ j) *
          (SemidirectProduct.inl (x ^ d) * SemidirectProduct.inr (y ^ m)) := by
            refine SemidirectProduct.ext ?_ ?_
            · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
                SemidirectProduct.right_inl, SemidirectProduct.left_inr, MonoidHom.id_apply,
                MulAut.one_apply, mul_one, hs]
              exact mul_comm ((y ^ j) (x ^ d)) (x ^ c)
            · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
                SemidirectProduct.right_inr, one_mul, zpow_add]
    _ = (SemidirectProduct.inl x : Holomorph C) ^ c * (SemidirectProduct.inr y) ^ j *
          ((SemidirectProduct.inl x) ^ d * (SemidirectProduct.inr y) ^ m) := by
            rw [map_zpow, map_zpow, map_zpow, map_zpow]

/-- Bundled group homomorphism `MulAut (Holomorph C) →* Holomorph C` associated to an odd prime `p`,
`e > 0`, a group `C` of cardinality `2 * p ^ e`, and generators `x ∈ C` and `y ∈ Aut(C)` satisfying
`y x = x ^ k` (`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`). -/
@[expose] noncomputable def autToHolomorphHom
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k) :
    MulAut (Holomorph C) →* Holomorph C where
  toFun := autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx
  map_one' := autToHolomorphFun_one hp hodd he hcard hx hy hk hk_gt hk_lt hyx
  map_mul' := autToHolomorphFun_mul hp hodd he hcard hx hy hk hk_gt hk_lt hyx

/-- For an odd prime `p`, `e > 0`, a group `C` of cardinality `2 * p ^ e`, and generators `x ∈ C`
and `y ∈ Aut(C)` satisfying `y x = x ^ k` (`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`), the
group homomorphism `autToHolomorphHom : MulAut (Holomorph C) →* Holomorph C` is injective. -/
theorem autToHolomorphHom_injective
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k) :
    Function.Injective (autToHolomorphHom hp hodd he hcard hx hy hk hk_gt hk_lt hyx) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro α hα
  rw [MonoidHom.mem_ker] at hα
  change autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α = 1 at hα
  rcases autToHolomorphFun_spec hp hodd he hcard hx hy hk hk_gt hk_lt hyx α with
    ⟨c, j, hαx, hαy, hψ⟩
  have hα_prod : SemidirectProduct.inl (x ^ c) * SemidirectProduct.inr (y ^ j) =
      (1 : Holomorph C) := by
    calc
      SemidirectProduct.inl (x ^ c) * SemidirectProduct.inr (y ^ j)
          = (SemidirectProduct.inl x : Holomorph C) ^ c * (SemidirectProduct.inr y) ^ j := by
              rw [← map_zpow, ← map_zpow]
      _ = autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α := hψ.symm
      _ = 1 := hα
  have hxc : x ^ c = 1 := by
    have hl := congrArg SemidirectProduct.left hα_prod
    rw [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, MonoidHom.id_apply, MulAut.one_apply, mul_one] at hl
    exact hl
  have hyj : y ^ j = 1 := by
    have hr := congrArg SemidirectProduct.right hα_prod
    rw [SemidirectProduct.mul_right, SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      one_mul] at hr
    exact hr
  have hfix_x : α (SemidirectProduct.inl x) = SemidirectProduct.inl x := by
    rw [hαx, hyj, MulAut.one_apply]
  have hfix_y : α (SemidirectProduct.inr y) = SemidirectProduct.inr y := by
    rw [hαy, ← map_zpow, hxc, map_one, one_mul]
  rw [Subgroup.mem_bot]
  obtain ⟨_, _, hnf⟩ := generator_normal_form hp hodd he hcard hx hy
  apply MulEquiv.ext
  intro w
  rcases hnf w with ⟨a, b, _, rfl⟩
  rw [map_mul, map_zpow, map_pow, hfix_x, hfix_y, MulAut.one_apply]

/-- For an odd prime `p`, `e > 0`, a group `C` of cardinality `2 * p ^ e`, and generators `x ∈ C`
and `y ∈ Aut(C)` satisfying `y x = x ^ k` (`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`), the
group homomorphism `autToHolomorphHom : MulAut (Holomorph C) →* Holomorph C` is surjective. -/
theorem autToHolomorphHom_surjective
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k) :
    Function.Surjective (autToHolomorphHom hp hodd he hcard hx hy hk hk_gt hk_lt hyx) := by
  have : Finite C := Nat.finite_of_card_ne_zero (hcard ▸ (two_mul_prime_pow_pos hp).ne')
  have : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  let : CommGroup C := IsCyclic.commGroup
  obtain ⟨hord_x, hord_y, hnf⟩ := generator_normal_form hp hodd he hcard hx hy
  have hord_u : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient :=
    orderOf_unitOfIsCoprime_eq_totient hp hcard hx hy hk hyx
  intro z
  rcases hnf z with ⟨c, j, _, rfl⟩
  let N : Subgroup (Holomorph C) := (SemidirectProduct.rightHom : Holomorph C →* MulAut C).ker
  let m : ℕ := (2 * p ^ e).totient
  have hm_pos : 0 < m := totient_two_mul_prime_pow_pos hp hodd he
  have hsurj_right : Function.Surjective (SemidirectProduct.rightHom : Holomorph C →* MulAut C) :=
    SemidirectProduct.rightHom_surjective
  let qEquiv : Holomorph C ⧸ N ≃* MulAut C :=
    QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom hsurj_right
  have hqEquiv_mk : ∀ w : Holomorph C, qEquiv (w : Holomorph C ⧸ N) = w.right := fun _ ↦ rfl
  have hcard_q : Nat.card (Holomorph C ⧸ N) = m := by
    rw [Nat.card_congr qEquiv.toEquiv, IsCyclic.card_mulAut, hcard]
  let g : Holomorph C := SemidirectProduct.inr y
  let g₀ : Holomorph C := (SemidirectProduct.inl x) ^ c * SemidirectProduct.inr y
  have hg_gen : Subgroup.zpowers (g : Holomorph C ⧸ N) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hmem_aut : qEquiv q ∈ Subgroup.zpowers y := hy ▸ Subgroup.mem_top _
    rcases Subgroup.mem_zpowers_iff.mp hmem_aut with ⟨r, hr⟩
    refine Subgroup.mem_zpowers_iff.mpr ⟨r, ?_⟩
    apply qEquiv.injective
    rw [map_zpow, hqEquiv_mk g, SemidirectProduct.right_inr, hr]
  have hg₀_eq_g : (g₀ : Holomorph C ⧸ N) = (g : Holomorph C ⧸ N) := by
    apply qEquiv.injective
    rw [hqEquiv_mk, hqEquiv_mk]
    have hinl_c : (SemidirectProduct.inl x : Holomorph C) ^ c = SemidirectProduct.inl (x ^ c) :=
      (MonoidHom.map_zpow (SemidirectProduct.inl : C →* Holomorph C) x c).symm
    change ((SemidirectProduct.inl x : Holomorph C) ^ c * SemidirectProduct.inr y).right =
      (SemidirectProduct.inr y : Holomorph C).right
    rw [hinl_c, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul]
  have hg₀_gen : Subgroup.zpowers (g₀ : Holomorph C ⧸ N) = ⊤ := by
    rwa [hg₀_eq_g]
  have hinl_mem_N : ∀ u : C, (SemidirectProduct.inl u : Holomorph C) ∈ N := fun u ↦ by
    change SemidirectProduct.rightHom (SemidirectProduct.inl u : Holomorph C) = 1
    exact SemidirectProduct.rightHom_inl u
  let eN : C ≃* N :=
    { toFun := fun u ↦ ⟨SemidirectProduct.inl u, hinl_mem_N u⟩
      invFun := fun t ↦ t.1.left
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        have hr : w.right = 1 := hw
        exact SemidirectProduct.ext rfl hr.symm
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (map_mul SemidirectProduct.inl u₁ u₂) }
  let yN : N ≃* N := eN.symm.trans ((y ^ j).trans eN)
  have hyN_coe : ∀ u : C,
      (yN ⟨SemidirectProduct.inl u, hinl_mem_N u⟩ : Holomorph C) =
        SemidirectProduct.inl ((y ^ j) u) := fun _ ↦ rfl
  have hy_m : y ^ m = 1 := by
    have hm_ord : m = orderOf y := hord_y.symm
    rw [hm_ord]
    exact pow_orderOf_eq_one y
  have hgm_eq_one : g ^ m = 1 := by
    change (SemidirectProduct.inr y : Holomorph C) ^ m = 1
    rw [← map_pow, hy_m, map_one]
  have hg₀m_eq_one : g₀ ^ m = 1 := by
    have hpow := inl_zpow_mul_inr_pow_pow hyx c 1 m
    simp only [one_mul, pow_one] at hpow
    have hsum_mod : (∑ i ∈ Finset.range m, k ^ i) ≡ 0 [ZMOD ((2 * p ^ e : ℕ) : ℤ)] :=
      ZMod.geom_sum_modEq_zero_of_orderOf_eq_totient hp hodd he hk hord_u
    have hcsum_mod : c * (∑ i ∈ Finset.range m, k ^ i) ≡ 0 [ZMOD (orderOf x : ℤ)] := by
      rw [hord_x]
      have hdvd := Int.modEq_zero_iff_dvd.mp hsum_mod
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd c)
    have hx_pow_one : x ^ (c * ∑ i ∈ Finset.range m, k ^ i) = 1 := by
      simpa using zpow_eq_zpow_iff_modEq.mpr hcsum_mod
    change ((SemidirectProduct.inl x : Holomorph C) ^ c * SemidirectProduct.inr y) ^ m = 1
    rw [hpow, ← map_zpow, hx_pow_one, map_one, ← map_pow, hy_m, map_one, mul_one]
  have hpow : ∀ h : g ^ m ∈ N, (yN ⟨g ^ m, h⟩ : Holomorph C) = g₀ ^ m := by
    intro h
    have h1 : (⟨g ^ m, h⟩ : N) = 1 := Subtype.ext hgm_eq_one
    rw [h1, map_one, Subgroup.coe_one, hg₀m_eq_one]
  have hcomm_aut : ∀ u v : MulAut C, u * v = v * u := fun u v ↦
    (IsCyclic.mulAutMulEquiv C).injective (by rw [map_mul, map_mul, mul_comm])
  have hconj : ∀ t : N, (yN (MulAut.conjNormal g t) : Holomorph C) =
      g₀ * (yN t : Holomorph C) * g₀⁻¹ := by
    rintro ⟨w, hw⟩
    let u : C := w.left
    have hw_eq : w = SemidirectProduct.inl u := by
      have hr : w.right = 1 := hw
      exact SemidirectProduct.ext rfl (hr.trans (SemidirectProduct.right_inl u).symm)
    have ht_eq : (⟨w, hw⟩ : N) = ⟨SemidirectProduct.inl u, hinl_mem_N u⟩ := Subtype.ext hw_eq
    rw [ht_eq]
    have hconj_g : MulAut.conjNormal g ⟨SemidirectProduct.inl u, hinl_mem_N u⟩ =
        ⟨SemidirectProduct.inl (y u), hinl_mem_N (y u)⟩ := by
      apply Subtype.ext
      change (SemidirectProduct.inr y : Holomorph C) * SemidirectProduct.inl u *
        (SemidirectProduct.inr y)⁻¹ = SemidirectProduct.inl (y u)
      rw [← map_inv, ← SemidirectProduct.inl_aut, MonoidHom.id_apply]
    rw [hconj_g, hyN_coe, hyN_coe]
    calc
      SemidirectProduct.inl ((y ^ j) (y u))
          = SemidirectProduct.inl (y ((y ^ j) u)) := by
              rw [← MulAut.mul_apply, hcomm_aut (y ^ j) y, MulAut.mul_apply]
      _ = SemidirectProduct.inr y * SemidirectProduct.inl ((y ^ j) u) *
            (SemidirectProduct.inr y)⁻¹ := by
              rw [← map_inv, ← SemidirectProduct.inl_aut, MonoidHom.id_apply]
      _ = (SemidirectProduct.inl x) ^ c *
            (SemidirectProduct.inr y * SemidirectProduct.inl ((y ^ j) u) *
              (SemidirectProduct.inr y)⁻¹) *
            ((SemidirectProduct.inl x) ^ c)⁻¹ := by
              rw [← map_inv (SemidirectProduct.inr : MulAut C →* Holomorph C),
                ← SemidirectProduct.inl_aut, MonoidHom.id_apply,
                ← map_zpow, ← map_inv, ← map_mul, ← map_mul]
              congr 1
              rw [mul_comm (x ^ c), mul_inv_cancel_right]
      _ = g₀ * SemidirectProduct.inl ((y ^ j) u) * g₀⁻¹ := by
              simp only [g₀]
              group
  rcases MulEquiv.existsUnique_extend_of_cyclic_quotient hm_pos hcard_q hcard_q yN
    hg_gen hg₀_gen hpow hconj with ⟨α, ⟨hαN, hαg⟩, _⟩
  refine ⟨α, ?_⟩
  have hαx : α (SemidirectProduct.inl x) = SemidirectProduct.inl ((y ^ (j : ℤ)) x) := by
    simpa [zpow_natCast] using (hαN ⟨SemidirectProduct.inl x, hinl_mem_N x⟩).trans (hyN_coe x)
  have hαy :
      α (SemidirectProduct.inr y) = (SemidirectProduct.inl x) ^ c * SemidirectProduct.inr y :=
    hαg
  change autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α = _
  rw [autToHolomorphFun_eq_of_apply hp hodd he hcard hx hy hk hk_gt hk_lt hyx α hαx hαy,
    zpow_natCast]

/-- Group isomorphism `MulAut (Holomorph C) ≃* Holomorph C` associated to an odd prime `p`, `e > 0`,
a group `C` of cardinality `2 * p ^ e`, and generators `x ∈ C` and `y ∈ Aut(C)` satisfying
`y x = x ^ k` (`IsCoprime k (2 * p ^ e)`, `1 < k < 2 * p ^ e`). -/
@[expose] noncomputable def autToHolomorphMulEquiv
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k) :
    MulAut (Holomorph C) ≃* Holomorph C :=
  MulEquiv.ofBijective
    (autToHolomorphHom hp hodd he hcard hx hy hk hk_gt hk_lt hyx)
    ⟨autToHolomorphHom_injective hp hodd he hcard hx hy hk hk_gt hk_lt hyx,
      autToHolomorphHom_surjective hp hodd he hcard hx hy hk hk_gt hk_lt hyx⟩

@[simp]
theorem autToHolomorphHom_apply
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) :
    autToHolomorphHom hp hodd he hcard hx hy hk hk_gt hk_lt hyx α =
      autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α :=
  rfl

@[simp]
theorem autToHolomorphMulEquiv_apply
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) :
    autToHolomorphMulEquiv hp hodd he hcard hx hy hk hk_gt hk_lt hyx α =
      autToHolomorphFun hp hodd he hcard hx hy hk hk_gt hk_lt hyx α :=
  rfl

/-! ### Existence of Generators and Main Isomorphism -/

/-- Every cyclic group `C` of cardinality `2 * p ^ e` (`p` an odd prime, `e > 0`) possesses
generators `x ∈ C` and `y ∈ Aut(C)` together with an integer `k` coprime to `2 * p ^ e` satisfying
`1 < k < 2 * p ^ e` and `y x = x ^ k`. -/
theorem exists_generator_pair_of_card_eq_two_mul_prime_pow
    [IsCyclic C] (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e) :
    ∃ (x : C) (y : MulAut C) (k : ℤ),
      Subgroup.zpowers x = ⊤ ∧
      Subgroup.zpowers y = ⊤ ∧
      IsCoprime k ((2 * p ^ e : ℕ) : ℤ) ∧
      1 < k ∧
      k < ((2 * p ^ e : ℕ) : ℤ) ∧
      y x = x ^ k := by
  have : Finite C := Nat.finite_of_card_ne_zero (hcard ▸ (two_mul_prime_pow_pos hp).ne')
  have hn_ge6 : 6 ≤ 2 * p ^ e := six_le_two_mul_prime_pow hp hodd he
  have : NeZero (2 * p ^ e) := ⟨by omega⟩
  rcases isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic C) with ⟨x, hx⟩
  have hp_ne2 : p ≠ 2 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hcyc_units : IsCyclic (ZMod (2 * p ^ e))ˣ :=
    (ZMod.isCyclic_units_two_mul_iff_of_odd (p ^ e) hodd.pow).mpr
      (ZMod.isCyclic_units_of_prime_pow p hp hp_ne2 e)
  have hx_all : ∀ g : C, g ∈ Subgroup.zpowers x := fun g ↦ hx ▸ Subgroup.mem_top g
  let eC : Multiplicative (ZMod (2 * p ^ e)) ≃* C := zmodMulEquivOfGenerator hx_all hcard
  let eAut : MulAut C ≃* (ZMod (2 * p ^ e))ˣ :=
    ((MulAut.congr eC).symm.trans (MulAutMultiplicative (ZMod (2 * p ^ e)))).trans
      (ZMod.AddAutEquivUnits (2 * p ^ e)).toMultiplicative
  have : IsCyclic (MulAut C) := eAut.isCyclic.mpr hcyc_units
  rcases isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (MulAut C)) with ⟨y, hy⟩
  let u : (ZMod (2 * p ^ e))ˣ := eAut y
  let kNat : ℕ := (u : ZMod (2 * p ^ e)).val
  let k : ℤ := (kNat : ℤ)
  have hk_cop_nat : kNat.Coprime (2 * p ^ e) := ZMod.val_coe_unit_coprime u
  have hk_cop : IsCoprime k ((2 * p ^ e : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Int.gcd (kNat : ℤ) ((2 * p ^ e : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact hk_cop_nat
  have hk_lt : k < ((2 * p ^ e : ℕ) : ℤ) := by
    have hlt_nat : kNat < 2 * p ^ e := ZMod.val_lt (u : ZMod (2 * p ^ e))
    exact Int.ofNat_lt.mpr hlt_nat
  have hyx : y x = x ^ k := by
    have hx_eC : x = eC (Multiplicative.ofAdd 1) :=
      (zmodMulEquivOfGenerator_apply_ofAdd_one hx_all hcard).symm
    have h_u_apply : y (eC (Multiplicative.ofAdd 1)) =
        eC (Multiplicative.ofAdd (u : ZMod (2 * p ^ e))) := by
      have hy_symm : y = eAut.symm u := (eAut.symm_apply_apply y).symm
      rw [hy_symm]
      change ((MulAut.congr eC) ((MulAutMultiplicative (ZMod (2 * p ^ e))).symm
        ((ZMod.AddAutEquivUnits (2 * p ^ e)).toMultiplicative.symm u)))
          (eC (Multiplicative.ofAdd 1)) =
        eC (Multiplicative.ofAdd (u : ZMod (2 * p ^ e)))
      rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply]
      congr 1
      change Multiplicative.ofAdd
        (((ZMod.AddAutEquivUnits (2 * p ^ e)).symm (Additive.ofMul u)) 1) =
        Multiplicative.ofAdd (u : ZMod (2 * p ^ e))
      rw [ZMod.AddAutEquivUnits_symm_apply]
      simp [AddAut.mulLeft, Units.smul_def]
    have hcast_u : (u : ZMod (2 * p ^ e)) = (k : ZMod (2 * p ^ e)) := by
      have hk_def : (k : ZMod (2 * p ^ e)) = ((kNat : ℕ) : ZMod (2 * p ^ e)) :=
        Int.cast_natCast kNat
      rw [hk_def]
      exact (ZMod.natCast_zmod_val (u : ZMod (2 * p ^ e))).symm
    calc
      y x = y (eC (Multiplicative.ofAdd 1)) := by rw [← hx_eC]
      _ = eC (Multiplicative.ofAdd (u : ZMod (2 * p ^ e))) := h_u_apply
      _ = eC (Multiplicative.ofAdd (k : ZMod (2 * p ^ e))) := by rw [hcast_u]
      _ = x ^ k := zmodMulEquivOfGenerator_apply_ofAdd_intCast hx_all hcard k
  have hk_gt : 1 < k := by
    have hval_pos : 0 < kNat := by
      by_contra h0
      have hv0 : kNat = 0 := by omega
      rw [hv0, Nat.coprime_zero_left] at hk_cop_nat
      omega
    have hval_ne1 : kNat ≠ 1 := by
      intro hv1
      have hu1 : u = 1 := by
        apply Units.ext
        have h1 : (u : ZMod (2 * p ^ e)) = ((kNat : ℕ) : ZMod (2 * p ^ e)) :=
          (ZMod.natCast_zmod_val (u : ZMod (2 * p ^ e))).symm
        rw [h1, hv1, Nat.cast_one, Units.val_one]
      have hy1 : y = 1 := eAut.injective (hu1.trans (map_one eAut).symm)
      rw [hy1, Subgroup.zpowers_one_eq_bot] at hy
      have hcard_aut : Nat.card (MulAut C) = 1 := by
        rw [← Subgroup.card_top, ← hy, Subgroup.card_bot]
      rw [IsCyclic.card_mulAut, hcard, ZMod.totient_two_mul_prime_pow hp hodd he] at hcard_aut
      have hp3 : 2 ≤ p - 1 := by
        have := hp.two_le
        rcases hodd with ⟨m, rfl⟩
        omega
      have hpow_pos : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
      nlinarith
    have h2 : 1 < kNat := by omega
    exact Int.ofNat_lt.mpr h2
  exact ⟨x, y, k, hx, hy, hk_cop, hk_gt, hk_lt, hyx⟩

/-- For an odd prime `p`, a positive integer `e > 0`, and a cyclic group `C` of cardinality
`2 * p ^ e`, the holomorph `Holomorph C` is isomorphic to its own automorphism group
`MulAut (Holomorph C)`. -/
noncomputable def mulEquivAutOfCardEqTwoMulPrimePow
    [IsCyclic C] (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e) :
    Holomorph C ≃* MulAut (Holomorph C) := by
  let spec := exists_generator_pair_of_card_eq_two_mul_prime_pow (C := C) hp hodd he hcard
  have h := spec.choose_spec.choose_spec.choose_spec
  exact (autToHolomorphMulEquiv hp hodd he hcard h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2).symm

/-- For an odd prime `p`, a positive integer `e > 0`, and a cyclic group `C` of cardinality
`2 * p ^ e`, the type of group isomorphisms `Holomorph C ≃* MulAut (Holomorph C)` is nonempty. -/
theorem nonempty_mulEquiv_aut_of_card_eq_two_mul_prime_pow
    [IsCyclic C] (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e) :
    Nonempty (Holomorph C ≃* MulAut (Holomorph C)) :=
  ⟨mulEquivAutOfCardEqTwoMulPrimePow hp hodd he hcard⟩

/-- Group isomorphism between `Holomorph (Multiplicative (ZMod n))` and its automorphism group
when `n = 2 * p ^ e` for an odd prime `p` and a positive integer `e > 0`. -/
noncomputable def mulEquivAutMultiplicativeZModTwoMulPrimePow
    {p e n : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 0 < e) (hn : n = 2 * p ^ e) :
    Holomorph (Multiplicative (ZMod n)) ≃* MulAut (Holomorph (Multiplicative (ZMod n))) := by
  have : NeZero n := ⟨by rw [hn]; exact (two_mul_prime_pow_pos hp).ne'⟩
  have hcard : Nat.card (Multiplicative (ZMod n)) = 2 * p ^ e := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, hn]
  exact mulEquivAutOfCardEqTwoMulPrimePow hp hodd he hcard

end MainConstruction

/-! ### Intended-Domain Non-Vacuity Benchmark (`p = 3, e = 1, n = 6`) -/

section Benchmark

/-- Concrete benchmark on `Holomorph (Multiplicative (ZMod 6))` (`6 = 2 * 3 ^ 1`): its cardinality
is `12`, its center is nontrivial (`Subgroup.center G ≠ ⊥`), and it is isomorphic to its own
automorphism group `MulAut G`. -/
theorem holomorph_zmod_six_benchmark :
    let G := Holomorph (Multiplicative (ZMod 6))
    Nat.card G = 12 ∧
      Subgroup.center G ≠ ⊥ ∧
      Nonempty (G ≃* MulAut G) := by
  intro G
  have hcardC : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    simp [Nat.card_eq_fintype_card]
  have hcardG : Nat.card G = 12 := by
    rw [Holomorph.card_eq, IsCyclic.card_mulAut, hcardC]
    decide
  have hcenter := Holomorph.center_multiplicative_zmod_eq_pair_of_even (n := 6) (by decide)
  have hne : (SemidirectProduct.inl (Multiplicative.ofAdd (3 : ZMod 6)) : G) ≠ 1 := by
    intro h
    have h0 : (3 : ZMod 6) = 0 :=
      Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
    revert h0
    decide
  have hcenter_ne_bot : Subgroup.center G ≠ ⊥ := by
    intro hbot
    have hmem : (SemidirectProduct.inl (Multiplicative.ofAdd ((6 / 2 : ℕ) : ZMod 6)) : G) ∈
        (Subgroup.center G : Set G) := by
      rw [hcenter]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rw [hbot] at hmem
    exact hne (by simpa using hmem)
  have hiso : Nonempty (G ≃* MulAut G) :=
    ⟨mulEquivAutMultiplicativeZModTwoMulPrimePow (p := 3) (e := 1) (n := 6)
      Nat.prime_three (by decide) (by decide) rfl⟩
  exact ⟨hcardG, hcenter_ne_bot, hiso⟩

end Benchmark

end Holomorph

end Papers.arxiv_2407_18435
