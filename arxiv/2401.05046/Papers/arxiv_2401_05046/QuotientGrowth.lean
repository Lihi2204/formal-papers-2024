module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.VirtuallyAbelian
public import Papers.arxiv_2401_05046.LatticeIndex

/-!
# Twisted Conjugacy Quotient Growth in Virtually Abelian Groups (Section 5)

Formalization of Section 5 (`\label{sec:quotient growth}`, Definitions of `powNormalSubgroup` and
`quotientTwistedConjGrowthFn`, Lemma 5.1, Theorem 5.4, and Corollary 5.5) of Dekimpe and
Lathouwers, *The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`), in
standard Lean axioms.

## Main declarations

- `powNormalSubgroup`, `powNormalSubgroup_normal`, `powNormalSubgroup_finiteIndex`:
  the finite-index characteristic normal subgroup $k N \trianglelefteq G$ ($k \in \mathbb{N}_0$)
  of a normal finite-index torsion-free abelian subgroup $N \trianglelefteq_{\mathrm{fin}} G$.
- `quotientEndo`, `quotientTwistedConjGrowthFn`, `quotientTwistedConjGrowthFn_nonneg`:
  the induced endomorphism $\overline{\varphi}_k$ on $G / (k N)$ and the twisted conjugacy
  quotient growth function $f_Q(k) = R(\overline{\varphi}_k)$.
- `isTwistedConj_quotient_rightMulMap_iff`:
  Lemma 5.1, characterizing $\overline{\varphi}_k$-twisted conjugacy of cosets
  $i^a(x) (k N)$ and $i^a(y) (k N)$.
- `quotientTwistedConjGrowthFn_bigTheta`:
  Theorem 5.4, $f_Q(k) = \Theta(k^{\mathrm{rank}(N) - \min_{g \in G}
    \mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N)})$.
- `twistedConjGrowthFn_quasiEquiv_quotientGrowth`:
  Corollary 5.5, $f_R^S \sim f_Q$ and
  $f_R^S(k) = \Theta(f_Q(k)) = \Theta(k^{\mathrm{rank}(N) - \min_{g \in G}
    \mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N)})$.

## Source correspondence

- `main.tex` (Section 5, lines 567–660):
  - Definition of $\overline{\varphi}_k$ and $f_Q(k) = R(\overline{\varphi}_k)$ (lines 568–569):
    `powNormalSubgroup`, `quotientEndo`, `quotientTwistedConjGrowthFn`.
  - `\label{lem:virt ab finite union quotient}`: `isTwistedConj_quotient_rightMulMap_iff`.
  - `\label{thm:quotient growth}`: `quotientTwistedConjGrowthFn_bigTheta`.
  - `\label{cor:tc and quotient growth equivalent}`:
    `twistedConjGrowthFn_quasiEquiv_quotientGrowth`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Papers.arxiv_2401_05046

/-! ### Finite-Index Characteristic Subgroup $k N \trianglelefteq G$ -/

section QuotientSetup

/-- The subgroup $N^k = \{x^k \mid x \in N\}$ (in additive notation, $k N$) inside `G`, where `N`
is a commutative subgroup of `G`. -/
def powNormalSubgroup {G : Type*} [Group G] (N : Subgroup G) [IsMulCommutative N] (k : ℕ) :
    Subgroup G where
  carrier := {g : G | ∃ x : N, (x : G) ^ k = g}
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x * y, ?_⟩
    have hcomm : (x : N) * y = y * x := mul_comm' x y
    have hc : Commute (x : G) (y : G) := congrArg Subtype.val hcomm
    rw [Subgroup.coe_mul, hc.mul_pow]
  one_mem' := ⟨1, one_pow k⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x⁻¹, ?_⟩
    rw [Subgroup.coe_inv, inv_pow]

/-- Definitional unfolding of `powNormalSubgroup`. -/
theorem powNormalSubgroup_def {G : Type*} [Group G] (N : Subgroup G) [IsMulCommutative N]
    (k : ℕ) :
    (powNormalSubgroup N k : Set G) = {g : G | ∃ x : N, (x : G) ^ k = g} := rfl

/-- Membership characterization for `powNormalSubgroup`. -/
@[simp, grind =] theorem mem_powNormalSubgroup_iff {G : Type*} [Group G] (N : Subgroup G)
    [IsMulCommutative N] (k : ℕ) (g : G) :
    g ∈ powNormalSubgroup N k ↔ ∃ x : N, (x : G) ^ k = g := Iff.rfl

/-- `powNormalSubgroup N k` is contained in `N`. -/
theorem powNormalSubgroup_le {G : Type*} [Group G] (N : Subgroup G) [IsMulCommutative N]
    (k : ℕ) :
    powNormalSubgroup N k ≤ N := by
  rintro _ ⟨x, rfl⟩
  exact N.pow_mem x.2 k

/-- If `N` is normal in `G`, then `powNormalSubgroup N k` is normal in `G`. -/
instance powNormalSubgroup_normal {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (k : ℕ) : (powNormalSubgroup N k).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    refine ⟨MulAut.conjNormal g x, ?_⟩
    change (g * (x : G) * g⁻¹) ^ k = g * (x : G) ^ k * g⁻¹
    rw [conj_pow]

/-- If `N.map φ ≤ N`, then `(powNormalSubgroup N k).map φ ≤ powNormalSubgroup N k`. -/
theorem powNormalSubgroup_map_le {G : Type*} [Group G] (N : Subgroup G) [IsMulCommutative N]
    (φ : G →* G) (hφ : N.map φ ≤ N) (k : ℕ) :
    (powNormalSubgroup N k).map φ ≤ powNormalSubgroup N k := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨⟨φ x.1, hφ ⟨x.1, x.2, rfl⟩⟩, ?_⟩
  rw [map_pow]

/-- When `G` is finitely generated, `N` has finite index in `G`, and `k ≠ 0`,
`powNormalSubgroup N k` has finite index in `G`. -/
theorem powNormalSubgroup_finiteIndex {G : Type*} [Group G] [Group.FG G] (N : Subgroup G)
    [N.FiniteIndex] [IsMulCommutative N] {k : ℕ} (hk : k ≠ 0) :
    (powNormalSubgroup N k).FiniteIndex := by
  have hN_fg : Group.FG N := (Group.fg_iff_fg_of_finiteIndex N).mp inferInstance
  let instCommN : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  let powN : N →* N := @powMonoidHom N instCommN.toCommMonoid k
  have hpow_fi : powN.range.FiniteIndex :=
    @Subgroup.finiteIndex_range_powMonoidHom_of_fg N instCommN hN_fg k hk
  have h_eq : powN.range.map N.subtype = powNormalSubgroup N k := by
    ext g
    simp only [Subgroup.mem_map, MonoidHom.mem_range, Subgroup.coe_subtype,
      mem_powNormalSubgroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x ^ k, ⟨x, rfl⟩, rfl⟩
  rw [← h_eq]
  exact ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hpow_fi.index_ne_zero (inferInstance : N.FiniteIndex).index_ne_zero⟩

/-- The induced endomorphism $\overline{\varphi}_k : G / (k N) \to G / (k N)$ on the finite
quotient $G / (k N)$. -/
def quotientEndo {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (φ : G →* G) (hφ : N.map φ ≤ N) (k : ℕ) :
    (G ⧸ powNormalSubgroup N k) →* (G ⧸ powNormalSubgroup N k) :=
  QuotientGroup.map (powNormalSubgroup N k) (powNormalSubgroup N k) φ
    (Subgroup.map_le_iff_le_comap.mp (powNormalSubgroup_map_le N φ hφ k))

/-- Definitional unfolding of `quotientEndo`. -/
theorem quotientEndo_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (φ : G →* G) (hφ : N.map φ ≤ N) (k : ℕ) :
    quotientEndo N φ hφ k =
      QuotientGroup.map (powNormalSubgroup N k) (powNormalSubgroup N k) φ
        (Subgroup.map_le_iff_le_comap.mp (powNormalSubgroup_map_le N φ hφ k)) := rfl

/-- Evaluation of `quotientEndo` on cosets of `powNormalSubgroup N k`. -/
@[simp, grind =] theorem quotientEndo_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (k : ℕ) (g : G) :
    quotientEndo N φ hφ k (QuotientGroup.mk g) = QuotientGroup.mk (φ g) := rfl

/-- The twisted conjugacy quotient growth function
$f_Q(k) = R(\overline{\varphi}_k)$ (defined as `0` at `k = 0`). -/
noncomputable def quotientTwistedConjGrowthFn {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (r : ℝ) : ℝ :=
  if 0 < ⌊r⌋₊ then
    ((ENat.toNat (reidemeisterNumber (quotientEndo N φ hφ ⌊r⌋₊)) : ℕ) : ℝ)
  else 0

/-- Definitional unfolding of `quotientTwistedConjGrowthFn`. -/
theorem quotientTwistedConjGrowthFn_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (r : ℝ) :
    quotientTwistedConjGrowthFn N φ hφ r =
      if 0 < ⌊r⌋₊ then
        ((ENat.toNat (reidemeisterNumber (quotientEndo N φ hφ ⌊r⌋₊)) : ℕ) : ℝ)
      else 0 := rfl

/-- Nonnegativity of `quotientTwistedConjGrowthFn`. -/
theorem quotientTwistedConjGrowthFn_nonneg {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (r : ℝ) :
    0 ≤ quotientTwistedConjGrowthFn N φ hφ r := by
  rw [quotientTwistedConjGrowthFn_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- At positive natural numbers `k : ℕ`, `quotientTwistedConjGrowthFn N φ hφ k` equals
the cardinality of `MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)`. -/
theorem quotientTwistedConjGrowthFn_nat_pos {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] [IsMulCommutative N] (φ : G →* G)
    (hφ : N.map φ ≤ N) {k : ℕ} (hk : 0 < k) :
    quotientTwistedConjGrowthFn N φ hφ k =
      ((Nat.card (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) : ℕ) : ℝ) := by
  have : (powNormalSubgroup N k).FiniteIndex := powNormalSubgroup_finiteIndex N hk.ne'
  have : Finite (G ⧸ powNormalSubgroup N k) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) :=
    Finite.of_surjective _ Quotient.mk_surjective
  rw [quotientTwistedConjGrowthFn_def, Nat.floor_natCast, ite_eq_left hk, reidemeisterNumber_def,
    ENat.card_eq_coe_natCard, ENat.toNat_natCast]

end QuotientSetup

/-! ### Finite-Union Twisted Conjugacy Characterization in Quotients (Lemma 5.1) -/

section QuotientLemmas

/-- Finite-union characterization of twisted conjugacy in the finite quotient $G / (k N)$:
for any $k \in \mathbb{N}$, $a \in A$, and $x, y \in N$, the cosets
$i^a(x) (k N)$ and $i^a(y) (k N)$ are $\overline{\varphi}_k$-twisted conjugate in $G / (k N)$
if and only if there exist $c \in E^a$, $z \in N$, and $w \in k N$ such that
$x = \tau_c(y) \cdot (\tau_a(\varphi^a(c)))^{-1} \cdot
  (z \cdot (\tau_a \circ \varphi|_N)(z)^{-1}) \cdot w$. -/
theorem isTwistedConj_quotient_rightMulMap_iff {G : Type*} [Group G] (N : Subgroup G)
    [hN : N.Normal] [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {A : Finset G}
    (hA_cover : ∀ g : G, ∃ c ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N c)
    (k : ℕ) (a : G) (x y : N) :
    let K := powNormalSubgroup N k
    MonoidHom.IsTwistedConj (quotientEndo N φ hφ k)
      (QuotientGroup.mk (rightMulMap N a x))
      (QuotientGroup.mk (rightMulMap N a y)) ↔
      ∃ (c : G) (_ : c ∈ eSet N φ A a) (hc : phiTwisted φ a c ∈ N), ∃ z : N, ∃ w : N,
        (w : G) ∈ K ∧
        x = MulAut.conjNormal c y *
          (MulAut.conjNormal a ⟨phiTwisted φ a c, hc⟩)⁻¹ *
          (z * (twistedEndo N φ hφ a z)⁻¹) * w := by
  classical
  intro K
  have hsymm :
      MonoidHom.IsTwistedConj (quotientEndo N φ hφ k)
          (QuotientGroup.mk (rightMulMap N a x))
          (QuotientGroup.mk (rightMulMap N a y)) ↔
        MonoidHom.IsTwistedConj (quotientEndo N φ hφ k)
          (QuotientGroup.mk (rightMulMap N a y))
          (QuotientGroup.mk (rightMulMap N a x)) :=
    ⟨MonoidHom.IsTwistedConj.symm, MonoidHom.IsTwistedConj.symm⟩
  rw [hsymm]
  refine ⟨?_, ?_⟩
  · rintro ⟨qg, hqg⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qg
    obtain ⟨c, hcA, hgc⟩ := hA_cover g
    have hgc' : (QuotientGroup.mk c : G ⧸ N) = QuotientGroup.mk g := hgc.symm
    rw [QuotientGroup.eq] at hgc'
    have hg_inv : g * c⁻¹ ∈ N := by
      have hconj := hN.conj_mem (c⁻¹ * g) hgc' c
      simpa [mul_assoc] using hconj
    let z : N := ⟨g * c⁻¹, hg_inv⟩
    have hgz : g = (z : G) * c := (inv_mul_cancel_right g c).symm
    have hq_eq : (QuotientGroup.mk (g * ((y : G) * a) * (φ g)⁻¹) : G ⧸ K) =
        QuotientGroup.mk ((x : G) * a) := by
      simpa only [MonoidHom.twistedConj_def, quotientEndo_mk, rightMulMap_apply,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hqg
    rw [QuotientGroup.eq] at hq_eq
    have hK_right : (g * ((y : G) * a) * (φ g)⁻¹)⁻¹ * ((x : G) * a) ∈ K := hq_eq
    let w₀ : G := (g * ((y : G) * a) * (φ g)⁻¹)⁻¹ * ((x : G) * a)
    have hw₀_mem : w₀ ∈ K := hK_right
    have hK_le_N : K ≤ N := powNormalSubgroup_le N k
    have hw₀_N : w₀ ∈ N := hK_le_N hw₀_mem
    have hg_eq : (x : G) * a = (z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹ * w₀ := by
      have h1 : (g * ((y : G) * a) * (φ g)⁻¹) * w₀ = (x : G) * a := by
        dsimp only [w₀]; exact mul_inv_cancel_left _ _
      rw [← h1, hgz, map_mul, mul_inv_rev]
      group
    have hc_eSet : c ∈ eSet N φ A a := by
      rw [mem_eSet_iff]
      refine ⟨hcA, ?_⟩
      change (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk (c * a * (φ c)⁻¹)
      rw [QuotientGroup.eq]
      have h_ax : a⁻¹ * ((x : G) * a) ∈ N := by
        simpa [mul_assoc] using hN.conj_mem x.1 x.2 a⁻¹
      have h1 : a⁻¹ * (z : G) * a ∈ N := by
        simpa only [inv_inv] using hN.conj_mem _ z.2 a⁻¹
      have h2 : a⁻¹ * (c * (y : G) * c⁻¹) * a ∈ N := by
        simpa only [inv_inv] using hN.conj_mem _ (hN.conj_mem _ y.2 c) a⁻¹
      have h_φz : φ (z : G) ∈ N := hφ ⟨z.1, z.2, rfl⟩
      have h_lhs : a⁻¹ * ((z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹ * w₀) =
          (a⁻¹ * (z : G) * a) * (a⁻¹ * (c * (y : G) * c⁻¹) * a) *
            (a⁻¹ * (c * a * (φ c)⁻¹)) * (φ (z : G))⁻¹ * w₀ := by group
      have h_lhs_mem :
          a⁻¹ * ((z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹ * w₀) ∈ N := by
        rw [← hg_eq]
        exact h_ax
      rw [h_lhs] at h_lhs_mem
      have h_nw : a⁻¹ * (z : G) * a * (a⁻¹ * (c * (y : G) * c⁻¹) * a) *
          (a⁻¹ * (c * a * (φ c)⁻¹)) * (φ (z : G))⁻¹ ∈ N := by
        have h := N.mul_mem h_lhs_mem (N.inv_mem hw₀_N)
        simpa [mul_assoc] using h
      have h_nφ : a⁻¹ * (z : G) * a * (a⁻¹ * (c * (y : G) * c⁻¹) * a) *
          (a⁻¹ * (c * a * (φ c)⁻¹)) ∈ N := by
        have h := N.mul_mem h_nw h_φz
        simpa [mul_assoc] using h
      have h_fin := N.mul_mem (N.inv_mem (N.mul_mem h1 h2)) h_nφ
      simpa [mul_assoc] using h_fin
    have hcphi : phiTwisted φ a c ∈ N := phiTwisted_mem_of_mem_eSet N φ hc_eSet
    let wa : G := a * w₀ * a⁻¹
    have hwa_K : wa ∈ K := (inferInstance : K.Normal).conj_mem w₀ hw₀_mem a
    have hwa_N : wa ∈ N := hK_le_N hwa_K
    let w : N := ⟨wa, hwa_N⟩
    refine ⟨c, hc_eSet, hcphi, z, w, hwa_K, Subtype.ext ?_⟩
    have hφc_eq : (φ c)⁻¹ = a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹ := by
      rw [phiTwisted_def]; group
    let cy : N := MulAut.conjNormal c y
    let ap : N := (MulAut.conjNormal a ⟨phiTwisted φ a c, hcphi⟩)⁻¹
    let tz : N := (twistedEndo N φ hφ a z)⁻¹
    have hcomm_N : z * cy * ap * tz = cy * ap * (z * tz) := by
      rw [mul_assoc (z : N) cy ap, mul_comm' z (cy * ap)]
      simp only [mul_assoc]
    have hcoe_eq : (z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
        (a * (φ (z : G))⁻¹ * a⁻¹) = ((cy * ap * (z * tz) : N) : G) := by
      have h := congrArg Subtype.val hcomm_N
      simp only [cy, ap, tz, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        coe_twistedEndo_apply] at h
      have hinv_a : a * (phiTwisted φ a c)⁻¹ * a⁻¹ = (a * phiTwisted φ a c * a⁻¹)⁻¹ := by group
      have hinv_z : a * (φ (z : G))⁻¹ * a⁻¹ = (a * φ (z : G) * a⁻¹)⁻¹ := by group
      rw [hinv_a, hinv_z, h]
      rfl
    have hx_eq : ((x : G) * a) * a⁻¹ = (x : G) := mul_inv_cancel_right _ _
    calc (x : G) = ((x : G) * a) * a⁻¹ := hx_eq.symm
      _ = ((z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹ * w₀) * a⁻¹ := by rw [hg_eq]
      _ = ((z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
            (a * (φ (z : G))⁻¹ * a⁻¹)) * (a * w₀ * a⁻¹) := by
          rw [hφc_eq]; group
      _ = ((cy * ap * (z * tz) * w : N) : G) := by
          rw [Subgroup.coe_mul, hcoe_eq]
  · rintro ⟨c, _, hc, z, w, hwK, hx⟩
    refine ⟨QuotientGroup.mk ((z : G) * c), ?_⟩
    have hφc_eq : (φ c)⁻¹ = a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹ := by
      rw [phiTwisted_def]; group
    let cy : N := MulAut.conjNormal c y
    let ap : N := (MulAut.conjNormal a ⟨phiTwisted φ a c, hc⟩)⁻¹
    let tz : N := (twistedEndo N φ hφ a z)⁻¹
    have hcomm_N : z * cy * ap * tz = cy * ap * (z * tz) := by
      rw [mul_assoc (z : N) cy ap, mul_comm' z (cy * ap)]
      simp only [mul_assoc]
    have hcoe_eq : (z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
        (a * (φ (z : G))⁻¹ * a⁻¹) = ((cy * ap * (z * tz) : N) : G) := by
      have h := congrArg Subtype.val hcomm_N
      simp only [cy, ap, tz, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        coe_twistedEndo_apply] at h
      have hinv_a : a * (phiTwisted φ a c)⁻¹ * a⁻¹ = (a * phiTwisted φ a c * a⁻¹)⁻¹ := by group
      have hinv_z : a * (φ (z : G))⁻¹ * a⁻¹ = (a * φ (z : G) * a⁻¹)⁻¹ := by group
      rw [hinv_a, hinv_z, h]
      rfl
    have h_conj_eq : (z : G) * c * ((y : G) * a) * (φ ((z : G) * c))⁻¹ =
        ((cy * ap * (z * tz) : N) : G) * a := by
      calc (z : G) * c * ((y : G) * a) * (φ ((z : G) * c))⁻¹
          = (z : G) * (c * (y : G) * c⁻¹) * c * a * (φ c)⁻¹ * (φ (z : G))⁻¹ := by
            rw [map_mul, mul_inv_rev]; group
        _ = (z : G) * (c * (y : G) * c⁻¹) * c * a * (a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹) *
              (φ (z : G))⁻¹ := by rw [hφc_eq]
        _ = ((z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
              (a * (φ (z : G))⁻¹ * a⁻¹)) * a := by group
        _ = ((cy * ap * (z * tz) : N) : G) * a := by rw [hcoe_eq]
    have hq_lhs : (quotientEndo N φ hφ k).twistedConj (QuotientGroup.mk ((z : G) * c))
        (QuotientGroup.mk (rightMulMap N a y)) =
        QuotientGroup.mk ((z : G) * c * ((y : G) * a) * (φ ((z : G) * c))⁻¹) := by
      change (QuotientGroup.mk ((z : G) * c) : G ⧸ K) *
          QuotientGroup.mk (rightMulMap N a y) *
          (quotientEndo N φ hφ k (QuotientGroup.mk ((z : G) * c)))⁻¹ = _
      rw [quotientEndo_mk, rightMulMap_apply]
      rfl
    rw [hq_lhs, h_conj_eq, QuotientGroup.eq]
    have hinv_eq : (((cy * ap * (z * tz) : N) : G) * a)⁻¹ *
        ((rightMulMap N a x : G)) = a⁻¹ * (w : G) * a := by
      rw [rightMulMap_apply, hx]
      simp only [cy, ap, tz, Subgroup.coe_mul]
      group
    rw [hinv_eq]
    simpa only [inv_inv] using (inferInstance : K.Normal).conj_mem _ hwK a⁻¹

end QuotientLemmas

/-! ### Quotient Growth Theorem (Theorem 5.4) and Equivalence Corollary (Corollary 5.5) -/

section QuotientGrowthTheorem

/-- The set $\overline{F}^a(k) = \{[i^a(x) (k N)]_{\overline{\varphi}_k} \mid x \in N\}$ of
twisted conjugacy classes in $G / (k N)$ intersecting the coset $a N$. -/
def quotientLayerClasses {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (φ : G →* G) (hφ : N.map φ ≤ N) (k : ℕ) (a : G) :
    Set (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) :=
  {C | ∃ x : N, Quotient.mk (MonoidHom.twistedConjSetoid (quotientEndo N φ hφ k))
    (QuotientGroup.mk (rightMulMap N a x)) = C}

/-- Definitional unfolding of `quotientLayerClasses`. -/
theorem quotientLayerClasses_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (k : ℕ) (a : G) :
    quotientLayerClasses N φ hφ k a =
      {C | ∃ x : N, Quotient.mk (MonoidHom.twistedConjSetoid (quotientEndo N φ hφ k))
        (QuotientGroup.mk (rightMulMap N a x)) = C} := rfl

private lemma bigTheta_floor_quotient_index {N : Type*} [CommGroup N] [IsMulTorsionFree N]
    (hN_fg : Group.FG N) (H : Subgroup N) :
    BigTheta (fun r : ℝ ↦
        if 0 < ⌊r⌋₊ then ((H ⊔ (powMonoidHom ⌊r⌋₊ : N →* N).range).index : ℝ) else 0)
      (fun r ↦ r ^ (Module.finrank ℤ (Additive N) - Module.finrank ℤ (Additive H))) := by
  have h_nat : BigThetaNat
      (fun k ↦ (H ⊔ (powMonoidHom (α := N) k).range).index)
      (fun k ↦ k ^ (Module.finrank ℤ (Additive N) - Module.finrank ℤ (Additive H))) :=
    bigThetaNat_index_subgroup_sup_pow N H
  have h_floor : BigTheta
      (fun r : ℝ ↦ ((H ⊔ (powMonoidHom (α := N) ⌊r⌋₊).range).index : ℝ))
      (fun r ↦ r ^ (Module.finrank ℤ (Additive N) - Module.finrank ℤ (Additive H))) :=
    bigTheta_floor_of_bigThetaNat_pow h_nat
  refine (BigTheta.congr_left ⟨1, fun r hr ↦ ?_⟩).mpr h_floor
  have hr1 : (1 : ℝ) ≤ r := by simpa only [Nat.cast_one] using hr
  have hpos : 0 < ⌊r⌋₊ := Nat.floor_pos.mpr hr1
  rw [ite_eq_left hpos]

/-- Twisted conjugacy quotient growth: for any finitely generated virtually abelian group `G`,
normal finite-index torsion-free abelian subgroup `N ≤ G`, and endomorphism `φ : G →* G` leaving
`N` invariant (`N.map φ ≤ N`),
$f_Q(k) = \Theta(k^{\mathrm{rank}(N) - \min_{g \in G} \mathrm{rank}(\mathrm{Id}_N -
  \tau_g \circ \varphi|_N)})$. -/
theorem quotientTwistedConjGrowthFn_bigTheta {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [hN_norm : N.Normal] [N.FiniteIndex] [IsMulCommutative N]
    [IsMulTorsionFree N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    BigTheta (quotientTwistedConjGrowthFn N φ hφ)
      (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) := by
  classical
  have hN_fg : Group.FG N := (Group.fg_iff_fg_of_finiteIndex N).mp inferInstance
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  let _ : Fintype (G ⧸ N) := Subgroup.fintypeQuotientOfFiniteIndex
  let repQuot : (G ⧸ N) → G := fun q ↦
    if q = 1 then (1 : G) else Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrep_one : repQuot 1 = 1 := ite_eq_left (by simp)
  have hrep_mk : ∀ q : G ⧸ N, QuotientGroup.mk' N (repQuot q) = q := fun q ↦ by
    dsimp only [repQuot]
    split_ifs with hq
    · subst hq; simp
    · exact Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let A : Finset G := Finset.univ.image repQuot
  have h1A : (1 : G) ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hrep_one⟩
  have hA_cover : ∀ g : G, ∃ c ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N c := fun g ↦
    ⟨repQuot (QuotientGroup.mk' N g), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      (hrep_mk (QuotientGroup.mk' N g)).symm⟩
  have hlayer_θ : ∀ a ∈ A, BigTheta
      (fun r : ℝ ↦ if 0 < ⌊r⌋₊ then
        ((quotientLayerClasses N φ hφ ⌊r⌋₊ a).ncard : ℝ) else 0)
      (fun r ↦ r ^ (abelianRank N - langEndRank N φ hφ a)) := by
    intro a haA
    let H : Subgroup N := (MonoidHom.commLangHom (twistedEndo N φ hφ a)).range
    have hH_rank : Module.finrank ℤ (Additive H) = langEndRank N φ hφ a := by
      rw [langEndRank_def, endRank_def]
      exact (finrank_linearMap_range_toAdditive_eq
        (MonoidHom.commLangHom (twistedEndo N φ hφ a))).symm
    have h_idx_θ := bigTheta_floor_quotient_index hN_fg H
    rw [← abelianRank_eq_finrank, hH_rank] at h_idx_θ
    have h_sandwich : ∀ k : ℕ, 0 < k →
        let idx := (H ⊔ (powMonoidHom k : N →* N).range).index
        (idx : ℝ) / ((eSet N φ A a).card : ℝ) ≤
          ((quotientLayerClasses N φ hφ k a).ncard : ℝ) ∧
        ((quotientLayerClasses N φ hφ k a).ncard : ℝ) ≤ (idx : ℝ) := by
      intro k hk idx
      let K := powNormalSubgroup N k
      have : K.FiniteIndex := powNormalSubgroup_finiteIndex N hk.ne'
      have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) :=
        Finite.of_surjective _ Quotient.mk_surjective
      let L := H ⊔ (powMonoidHom k : N →* N).range
      have h_pow_fi : (powMonoidHom (α := N) k).range.FiniteIndex :=
        @Subgroup.finiteIndex_range_powMonoidHom_of_fg N _ hN_fg k hk.ne'
      have h_L_fi : L.FiniteIndex := Subgroup.finiteIndex_of_le (le_sup_right : _ ≤ L)
      let _ : Fintype (N ⧸ L) := Subgroup.fintypeQuotientOfFiniteIndex
      let _ : Fintype (quotientLayerClasses N φ hφ k a) := Fintype.ofFinite _
      let _ : Nonempty (eSet N φ A a) := ⟨⟨1, one_mem_eSet N φ h1A a⟩⟩
      let qmk := Quotient.mk (MonoidHom.twistedConjSetoid (quotientEndo N φ hφ k))
      have h_pow_mem : ∀ w : N, w ∈ (powMonoidHom k : N →* N).range ↔ (w : G) ∈ K := fun w ↦ by
        simp only [MonoidHom.mem_range, powMonoidHom_apply, K, mem_powNormalSubgroup_iff]
        refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
      let π₁ : (eSet N φ A a) × quotientLayerClasses N φ hφ k a → N ⧸ L := fun ⟨c, C⟩ ↦
        let x := Classical.choose C.2
        QuotientGroup.mk (MulAut.conjNormal c.1 x *
          (MulAut.conjNormal a ⟨phiTwisted φ a c.1, phiTwisted_mem_of_mem_eSet N φ c.2⟩)⁻¹)
      have hπ₁_surj : Function.Surjective π₁ := by
        intro r
        obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective r
        let C : quotientLayerClasses N φ hφ k a :=
          ⟨qmk (QuotientGroup.mk (rightMulMap N a x₀)), ⟨x₀, rfl⟩⟩
        let x := Classical.choose C.2
        have hx_eq : qmk (QuotientGroup.mk (rightMulMap N a x)) =
            qmk (QuotientGroup.mk (rightMulMap N a x₀)) := Classical.choose_spec C.2
        have hx_conj : MonoidHom.IsTwistedConj (quotientEndo N φ hφ k)
            (QuotientGroup.mk (rightMulMap N a x₀))
            (QuotientGroup.mk (rightMulMap N a x)) :=
          (Quotient.eq.mp hx_eq).symm
        obtain ⟨c, hcE, hcphi, z, w, hwK, hx₀⟩ :=
          (isTwistedConj_quotient_rightMulMap_iff N φ hφ hA_cover k a x₀ x).mp hx_conj
        refine ⟨(⟨c, hcE⟩, C), ?_⟩
        dsimp only [π₁]
        rw [QuotientGroup.eq]
        have hdiff : (MulAut.conjNormal c x *
            (MulAut.conjNormal a ⟨phiTwisted φ a c, hcphi⟩)⁻¹)⁻¹ * x₀ =
            (z * (twistedEndo N φ hφ a z)⁻¹) * w := by
          rw [hx₀]
          group
        rw [hdiff]
        refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z, ?_⟩)
          (Subgroup.mem_sup_right ((h_pow_mem w).mpr hwK))
        simp [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv]
      let π₂ : N ⧸ L → quotientLayerClasses N φ hφ k a := fun r ↦
        let x := Quotient.out r
        ⟨qmk (QuotientGroup.mk (rightMulMap N a x)), ⟨x, rfl⟩⟩
      have hπ₂_surj : Function.Surjective π₂ := by
        intro C
        obtain ⟨y, hyC⟩ := C.2
        refine ⟨QuotientGroup.mk y, Subtype.ext ?_⟩
        dsimp only [π₂]
        change qmk (QuotientGroup.mk
            (rightMulMap N a (Quotient.out (QuotientGroup.mk y : N ⧸ L)))) =
          C.1
        rw [← hyC]
        change qmk _ = qmk _
        rw [Quotient.eq]
        have h_out : QuotientGroup.mk (Quotient.out (QuotientGroup.mk y : N ⧸ L)) =
            (QuotientGroup.mk y : N ⧸ L) :=
          Quotient.out_eq _
        rw [QuotientGroup.eq] at h_out
        obtain ⟨h_in, hh_in, w_in, hw_in, hprod⟩ := Subgroup.mem_sup.mp h_out
        obtain ⟨z, hz⟩ := hh_in
        let x : N := Quotient.out (QuotientGroup.mk y : N ⧸ L)
        have hz' : z * (twistedEndo N φ hφ a z)⁻¹ = h_in := by
          simpa [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv]
            using hz
        have hc1 := one_mem_eSet N φ h1A a
        have hc1_phi : phiTwisted φ a 1 ∈ N := phiTwisted_mem_of_mem_eSet N φ hc1
        have h_ap1 : MulAut.conjNormal a ⟨phiTwisted φ a 1, hc1_phi⟩ = 1 := by
          ext; simp [phiTwisted_one, MulAut.conjNormal_apply]
        have hx_eq : x = MulAut.conjNormal (1 : G) y *
            (MulAut.conjNormal a ⟨phiTwisted φ a 1, hc1_phi⟩)⁻¹ *
            (z⁻¹ * (twistedEndo N φ hφ a z⁻¹)⁻¹) * w_in⁻¹ := by
          have hy1 : MulAut.conjNormal (1 : G) y = y := by
            ext; simp
          have hz_inv : z⁻¹ * (twistedEndo N φ hφ a z⁻¹)⁻¹ = h_in⁻¹ := by
            rw [map_inv, inv_inv, ← hz']
            rw [mul_inv_rev, inv_inv, mul_comm]
          rw [hy1, h_ap1, inv_one, mul_one, hz_inv]
          have h_xy : x⁻¹ * y = h_in * w_in := hprod.symm
          have h_yx : y⁻¹ * x = w_in⁻¹ * h_in⁻¹ := by
            have h := congrArg Inv.inv h_xy
            simpa only [mul_inv_rev, inv_inv] using h
          calc x = y * (y⁻¹ * x) := (mul_inv_cancel_left y x).symm
            _ = y * (w_in⁻¹ * h_in⁻¹) := by rw [h_yx]
            _ = y * h_in⁻¹ * w_in⁻¹ := by rw [mul_comm w_in⁻¹ h_in⁻¹, mul_assoc]
        exact (isTwistedConj_quotient_rightMulMap_iff N φ hφ hA_cover k a x y).mpr
          ⟨1, hc1, hc1_phi, z⁻¹, w_in⁻¹, K.inv_mem ((h_pow_mem w_in).mp hw_in), hx_eq⟩
      have hcard_L : Fintype.card (N ⧸ L) = idx := by
        dsimp only [idx, L]
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      have hcard_layer : Fintype.card (quotientLayerClasses N φ hφ k a) =
          (quotientLayerClasses N φ hφ k a).ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hle1 : idx ≤ (eSet N φ A a).card * (quotientLayerClasses N φ hφ k a).ncard := by
        rw [← hcard_L, ← hcard_layer, ← Fintype.card_coe (eSet N φ A a), ← Fintype.card_prod]
        exact Fintype.card_le_of_surjective π₁ hπ₁_surj
      have hle2 : (quotientLayerClasses N φ hφ k a).ncard ≤ idx := by
        rw [← hcard_L, ← hcard_layer]
        exact Fintype.card_le_of_surjective π₂ hπ₂_surj
      have heSet_pos : (0 : ℝ) < ((eSet N φ A a).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_eSet N φ h1A a⟩
      refine ⟨(div_le_iff₀ heSet_pos).mpr ?_, by exact_mod_cast hle2⟩
      simpa only [mul_comm] using (show (idx : ℝ) ≤
        ((eSet N φ A a).card : ℝ) * ((quotientLayerClasses N φ hφ k a).ncard : ℝ) from by
          exact_mod_cast hle1)
    let eCard : ℝ := ((eSet N φ A a).card : ℝ)
    have heCard_pos : 0 < eCard :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_eSet N φ h1A a⟩)
    obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := h_idx_θ
    refine ⟨c₁ / eCard, div_pos hc₁ heCard_pos, c₂, hc₂, max n₀ 1,
      lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun r hr ↦ ?_⟩
    have hr_n0 : (n₀ : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
    have hr_1 : (1 : ℝ) ≤ r := by
      have h := Nat.cast_le (α := ℝ).mpr (le_max_right n₀ 1)
      rw [Nat.cast_one] at h
      exact h.trans hr
    have hk_pos : 0 < ⌊r⌋₊ := Nat.floor_pos.mpr hr_1
    obtain ⟨hidx_lo, hidx_hi⟩ := hbd r hr_n0
    dsimp only at hidx_lo hidx_hi ⊢
    rw [ite_eq_left hk_pos] at hidx_lo hidx_hi ⊢
    obtain ⟨hs_lo, hs_hi⟩ := h_sandwich ⌊r⌋₊ hk_pos
    refine ⟨?_, hs_hi.trans hidx_hi⟩
    calc c₁ / eCard * r ^ (abelianRank N - langEndRank N φ hφ a)
        = (c₁ * r ^ (abelianRank N - langEndRank N φ hφ a)) / eCard := by ring
      _ ≤ ((H ⊔ (powMonoidHom ⌊r⌋₊ : N →* N).range).index : ℝ) / eCard :=
          div_le_div_of_nonneg_right hidx_lo heCard_pos.le
      _ ≤ ((quotientLayerClasses N φ hφ ⌊r⌋₊ a).ncard : ℝ) := hs_lo
  have hcover_classes : ∀ k : ℕ, 0 < k →
      (Set.univ : Set (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k))) =
        ⋃ a : A, quotientLayerClasses N φ hφ k a.1 := by
    intro k _
    ext C
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨qg, rfl⟩ := Quotient.exists_rep C
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qg
    obtain ⟨a, haA, hga⟩ := hA_cover g
    have hq : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g := hga.symm
    rw [QuotientGroup.eq] at hq
    have hx_mem : g * a⁻¹ ∈ N := by simpa [mul_assoc] using hN_norm.conj_mem _ hq a
    refine ⟨⟨a, haA⟩, ⟨g * a⁻¹, hx_mem⟩, ?_⟩
    simp only [rightMulMap_apply, inv_mul_cancel_right]
  let _ : Nonempty A := ⟨⟨1, h1A⟩⟩
  have h_sup_exp : abelianRank N - minLangEndRank N φ hφ =
      Finset.univ.sup (fun a : A ↦ abelianRank N - langEndRank N φ hφ a.1) := by
    have h_le : ∀ a : A, abelianRank N - langEndRank N φ hφ a.1 ≤
        abelianRank N - minLangEndRank N φ hφ := fun a ↦
      Nat.sub_le_sub_left (minLangEndRank_le N φ hφ a.1) _
    have h_ex : ∃ a : A, langEndRank N φ hφ a.1 = minLangEndRank N φ hφ := by
      obtain ⟨g, hg⟩ := exists_langEndRank_eq_minLangEndRank N φ hφ
      obtain ⟨a, haA, hga⟩ := hA_cover g
      refine ⟨⟨a, haA⟩, ?_⟩
      rw [← langEndRank_eq_of_mk'_eq N φ hφ hga, hg]
    apply le_antisymm
    · obtain ⟨a₀, ha₀⟩ := h_ex
      rw [← ha₀]
      exact Finset.le_sup (f := fun a : A ↦ abelianRank N - langEndRank N φ hφ a.1)
        (Finset.mem_univ a₀)
    · exact Finset.sup_le fun a _ ↦ h_le a
  have h_sum : BigTheta
      (fun r : ℝ ↦ ∑ a : A, if 0 < ⌊r⌋₊ then
        ((quotientLayerClasses N φ hφ ⌊r⌋₊ a.1).ncard : ℝ) else 0)
      (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) := by
    have h_sup' : (Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ abelianRank N - langEndRank N φ hφ a.1)) =
        abelianRank N - minLangEndRank N φ hφ := by
      rw [Finset.sup'_eq_sup, h_sup_exp]
    rw [← h_sup']
    exact BigTheta.sum_finset_pow Finset.univ_nonempty fun a _ ↦ hlayer_θ a.1 a.2
  have h_fQ_bd : ∀ r : ℝ, 1 ≤ r →
      (∑ a : A, ((quotientLayerClasses N φ hφ ⌊r⌋₊ a.1).ncard : ℝ)) / (A.card : ℝ) ≤
        quotientTwistedConjGrowthFn N φ hφ r ∧
      quotientTwistedConjGrowthFn N φ hφ r ≤
        ∑ a : A, ((quotientLayerClasses N φ hφ ⌊r⌋₊ a.1).ncard : ℝ) := by
    intro r hr1
    have hk_pos : 0 < ⌊r⌋₊ := Nat.floor_pos.mpr hr1
    let k := ⌊r⌋₊
    let K := powNormalSubgroup N k
    have : K.FiniteIndex := powNormalSubgroup_finiteIndex N hk_pos.ne'
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) :=
      Finite.of_surjective _ Quotient.mk_surjective
    have h_fQ_eq : quotientTwistedConjGrowthFn N φ hφ r =
        ((Nat.card (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) : ℕ) : ℝ) := by
      rw [quotientTwistedConjGrowthFn_def, ite_eq_left hk_pos, reidemeisterNumber_def,
        ENat.card_eq_coe_natCard, ENat.toNat_natCast]
    have h_nat_card : Nat.card (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) =
        (Set.univ : Set (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k))).ncard := by
      rw [Set.ncard_univ]
    rw [h_fQ_eq, h_nat_card, hcover_classes k hk_pos]
    have h_le_sum : ((⋃ a : A, quotientLayerClasses N φ hφ k a.1).ncard : ℝ) ≤
        ∑ a : A, ((quotientLayerClasses N φ hφ k a.1).ncard : ℝ) := by
      have h_nat : (⋃ a : A, quotientLayerClasses N φ hφ k a.1).ncard ≤
          ∑ a : A, (quotientLayerClasses N φ hφ k a.1).ncard := by
        let _ : Fintype (MonoidHom.TwistedConjClasses (quotientEndo N φ hφ k)) :=
          Fintype.ofFinite _
        have h_eq1 : (⋃ a : A, quotientLayerClasses N φ hφ k a.1).ncard =
            (Finset.univ.biUnion fun a : A ↦
              (quotientLayerClasses N φ hφ k a.1).toFinset).card := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext C
          simp only [Set.mem_iUnion, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ,
            Set.mem_toFinset]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, trivial, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
        rw [h_eq1]
        calc (Finset.univ.biUnion fun a : A ↦
              (quotientLayerClasses N φ hφ k a.1).toFinset).card
            ≤ ∑ a : A, ((quotientLayerClasses N φ hφ k a.1).toFinset).card :=
                Finset.card_biUnion_le
          _ = ∑ a : A, (quotientLayerClasses N φ hφ k a.1).ncard := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Set.ncard_eq_toFinset_card' (quotientLayerClasses N φ hφ k a.1)]
      exact_mod_cast h_nat
    have h_ge_each : ∀ a : A,
        ((quotientLayerClasses N φ hφ k a.1).ncard : ℝ) ≤
          ((⋃ b : A, quotientLayerClasses N φ hφ k b.1).ncard : ℝ) := fun a ↦ by
      have hnat : (quotientLayerClasses N φ hφ k a.1).ncard ≤
          (⋃ b : A, quotientLayerClasses N φ hφ k b.1).ncard :=
        Set.ncard_le_ncard (Set.subset_iUnion (fun b : A ↦ quotientLayerClasses N φ hφ k b.1) a)
          (Set.toFinite _)
      exact_mod_cast hnat
    have h_sum_le : ∑ a : A, ((quotientLayerClasses N φ hφ k a.1).ncard : ℝ) ≤
        (A.card : ℝ) * ((⋃ b : A, quotientLayerClasses N φ hφ k b.1).ncard : ℝ) := by
      calc ∑ a : A, ((quotientLayerClasses N φ hφ k a.1).ncard : ℝ)
          ≤ ∑ _a : A, ((⋃ b : A, quotientLayerClasses N φ hφ k b.1).ncard : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ h_ge_each a
        _ = (A.card : ℝ) * ((⋃ b : A, quotientLayerClasses N φ hφ k b.1).ncard : ℝ) := by
            simp [nsmul_eq_mul]
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1A⟩)
    exact ⟨(div_le_iff₀ hA_pos).mpr (by linarith [h_sum_le]), h_le_sum⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := h_sum
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1A⟩)
  refine ⟨c₁ / (A.card : ℝ), div_pos hc₁ hA_pos, c₂, hc₂, max n₀ 1,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun r hr ↦ ?_⟩
  have hr_n0 : (n₀ : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
  have hr_1 : (1 : ℝ) ≤ r := by
    have h := Nat.cast_le (α := ℝ).mpr (le_max_right n₀ 1)
    rw [Nat.cast_one] at h
    exact h.trans hr
  have hk_pos : 0 < ⌊r⌋₊ := Nat.floor_pos.mpr hr_1
  obtain ⟨hlo, hhi⟩ := hbd r hr_n0
  dsimp only at hlo hhi
  have h_sum_eq : (∑ a : A, if 0 < ⌊r⌋₊ then
        ((quotientLayerClasses N φ hφ ⌊r⌋₊ a.1).ncard : ℝ) else 0) =
      ∑ a : A, ((quotientLayerClasses N φ hφ ⌊r⌋₊ a.1).ncard : ℝ) :=
    Finset.sum_congr rfl fun a _ ↦ ite_eq_left hk_pos
  rw [h_sum_eq] at hlo hhi
  obtain ⟨hf_lo, hf_hi⟩ := h_fQ_bd r hr_1
  refine ⟨?_, hf_hi.trans hhi⟩
  calc c₁ / (A.card : ℝ) * r ^ (abelianRank N - minLangEndRank N φ hφ)
      = (c₁ * r ^ (abelianRank N - minLangEndRank N φ hφ)) / (A.card : ℝ) := by ring
    _ ≤ (∑ a : A, ((quotientLayerClasses N φ hφ ⌊r⌋₊ a.1).ncard : ℝ)) / (A.card : ℝ) :=
        div_le_div_of_nonneg_right hlo hA_pos.le
    _ ≤ quotientTwistedConjGrowthFn N φ hφ r := hf_lo

/-- Equivalence of twisted conjugacy growth and quotient growth: for any finitely generated
virtually abelian group `G` generated by `S : Finset G`, normal finite-index torsion-free abelian
subgroup `N ≤ G`, and endomorphism `φ : G →* G` leaving `N` invariant (`N.map φ ≤ N`), we have
`f_R^S ~ f_Q`, `f_R^S = Θ(f_Q)`, and both grow as
$\Theta(r^{\mathrm{rank}(N) - \min_{g \in G} \mathrm{rank}(\mathrm{Id}_N -
  \tau_g \circ \varphi|_N)})$. -/
theorem twistedConjGrowthFn_quasiEquiv_quotientGrowth {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [IsMulCommutative N] [IsMulTorsionFree N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    QuasiEquiv (twistedConjGrowthFn φ S) (quotientTwistedConjGrowthFn N φ hφ) ∧
      BigTheta (twistedConjGrowthFn φ S) (quotientTwistedConjGrowthFn N φ hφ) ∧
      BigTheta (twistedConjGrowthFn φ S)
        (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) ∧
      BigTheta (quotientTwistedConjGrowthFn N φ hφ)
        (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) := by
  have hG_fg : Group.FG G := Group.fg_iff.mpr ⟨(S : Set G), hS, S.finite_toSet⟩
  have hR := twistedConjGrowthFn_virtuallyAbelian_bigTheta N φ hφ hS
  have hQ := quotientTwistedConjGrowthFn_bigTheta N φ hφ
  let d := abelianRank N - minLangEndRank N φ hφ
  have hR_mono : MonotoneOn (twistedConjGrowthFn φ S) (Set.Ici 0) :=
    monotoneOn_twistedConjGrowthFn φ S
  have h_fQ_bdd : ∀ R₀ : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc (0 : ℝ) R₀,
      quotientTwistedConjGrowthFn N φ hφ r ≤ M := fun R₀ ↦ by
    let n : ℕ := ⌈max R₀ 0⌉₊
    let S_vals : Finset ℝ := (Finset.range (n + 1)).image
      (fun k : ℕ ↦ quotientTwistedConjGrowthFn N φ hφ k)
    have hS_ne : S_vals.Nonempty :=
      ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
    refine ⟨max 0 (S_vals.sup' hS_ne id), le_max_left _ _, fun r hr ↦ ?_⟩
    have hfl_le : ⌊r⌋₊ ≤ n := by
      refine Nat.floor_le_of_le ?_
      have h1 : r ≤ max R₀ 0 := hr.2.trans (le_max_left _ _)
      exact h1.trans (Nat.le_ceil _)
    have hmem : quotientTwistedConjGrowthFn N φ hφ ⌊r⌋₊ ∈ S_vals :=
      Finset.mem_image.mpr ⟨⌊r⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le hfl_le), rfl⟩
    have h_eq : quotientTwistedConjGrowthFn N φ hφ r =
        quotientTwistedConjGrowthFn N φ hφ (⌊r⌋₊ : ℕ) := by
      rw [quotientTwistedConjGrowthFn_def, quotientTwistedConjGrowthFn_def, Nat.floor_natCast]
    rw [h_eq]
    exact (Finset.le_sup' id hmem).trans (le_max_right _ _)
  have h_dom_of_bigTheta : ∀ {f g : ℝ → ℝ},
      (∀ r ≥ 0, 0 ≤ f r) → (∀ r ≥ 0, 0 ≤ g r) →
      BigTheta f (fun r ↦ r ^ d) → BigTheta g (fun r ↦ r ^ d) →
      (∀ R₀ : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc (0 : ℝ) R₀, f r ≤ M) →
      QuasiDom f g := by
    intro f g hf_nn hg_nn hf_θ hg_θ hf_bdd
    obtain ⟨_, _, c₂, hc₂, n₁, hn₁, hbd_f⟩ := hf_θ
    obtain ⟨d₁, hd₁, _, _, n₂, hn₂, hbd_g⟩ := hg_θ
    let N₀ : ℕ := max (max n₁ n₂) 1
    have hN₀_pos : 0 < N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    obtain ⟨M, hM_nn, hM_bd⟩ := hf_bdd (N₀ : ℝ)
    let c : ℝ := max (c₂ / d₁) 1
    let b : ℝ := max (N₀ : ℝ) (M + 1)
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨b, hb_pos, c, hc_pos, fun r hr ↦ ?_⟩
    have hcrb_ge : (N₀ : ℝ) ≤ c * r + b := by
      have h1 : (N₀ : ℝ) ≤ b := le_max_left _ _
      have h2 : 0 ≤ c * r := mul_nonneg hc_pos.le hr
      linarith
    have hr_crb : r ≤ c * r + b := by
      have h1 : 1 ≤ c := le_max_right _ _
      have h2 : r ≤ c * r := le_mul_of_one_le_left hr h1
      linarith
    have h_g_lo : d₁ * (c * r + b) ^ d ≤ g (c * r + b) :=
      (hbd_g (c * r + b) (le_trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
        hcrb_ge)).1
    by_cases hrN : r ≤ (N₀ : ℝ)
    · have hfM : f r ≤ M := hM_bd r ⟨hr, hrN⟩
      have hg_nn' : 0 ≤ g (c * r + b) := hg_nn (c * r + b) (by positivity)
      have hMb : M ≤ b := le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
      have hcb : 0 ≤ c * g (c * r + b) := mul_nonneg hc_pos.le hg_nn'
      linarith
    · push Not at hrN
      have hr_n1 : (n₁ : ℝ) ≤ r :=
        le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _))) hrN.le
      have hf_hi : f r ≤ c₂ * r ^ d := (hbd_f r hr_n1).2
      have h_pow_le : r ^ d ≤ (c * r + b) ^ d := pow_le_pow_left₀ hr hr_crb d
      calc f r ≤ c₂ * r ^ d := hf_hi
        _ ≤ c₂ * (c * r + b) ^ d := mul_le_mul_of_nonneg_left h_pow_le hc₂.le
        _ = (c₂ / d₁) * (d₁ * (c * r + b) ^ d) := by field_simp [hd₁.ne']
        _ ≤ c * g (c * r + b) :=
            mul_le_mul (le_max_left _ _) h_g_lo (mul_nonneg hd₁.le (by positivity)) hc_pos.le
        _ ≤ c * g (c * r + b) + b := le_add_of_nonneg_right hb_pos.le
  have hR_bdd : ∀ R₀ : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc (0 : ℝ) R₀,
      twistedConjGrowthFn φ S r ≤ M := fun R₀ ↦
    ⟨twistedConjGrowthFn φ S (max R₀ 0), twistedConjGrowthFn_nonneg φ S _,
      fun _ hr ↦ hR_mono hr.1 (Set.mem_Ici.mpr (le_max_right _ _)) (hr.2.trans (le_max_left _ _))⟩
  refine ⟨⟨?_, ?_⟩, hR.trans hQ.symm, hR, hQ⟩
  · exact h_dom_of_bigTheta (fun r _ ↦ twistedConjGrowthFn_nonneg φ S r)
      (fun r _ ↦ quotientTwistedConjGrowthFn_nonneg N φ hφ r) hR hQ hR_bdd
  · exact h_dom_of_bigTheta (fun r _ ↦ quotientTwistedConjGrowthFn_nonneg N φ hφ r)
      (fun r _ ↦ twistedConjGrowthFn_nonneg φ S r) hQ hR h_fQ_bdd

end QuotientGrowthTheorem

end Papers.arxiv_2401_05046

end
