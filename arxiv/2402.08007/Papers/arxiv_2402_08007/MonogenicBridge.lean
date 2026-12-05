module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.EtaleOrder.MonogenicZeta
public import Papers.arxiv_2402_08007.RecurrenceSolution

import Mathlib.Algebra.Algebra.Pi
import TauCeti.NumberTheory.LocalField.Monogenic

/-!
# Section 2 Monogenic Bridges and Zeta Polynomial Identifications

This module formalizes the remaining Section 2 statements of Malors Espinosa, *Zeta Functions of
Certain Quadratic Orders* (`arXiv:2402.08007v1`), and identifies the monogenic order zeta
polynomials from Yun's rationality and functional equation theorem with the explicit quadratic
polynomials $R_n$, $U_n$, and $S_n$:

1. **Dual-order isomorphism and Yun's rationality and functional equation theorem**:
   packages the rescaled self-duality isomorphism $\check{\Lambda} \simeq_\Lambda \Lambda$ and
   zeta coincidence $\zeta_{\Lambda, \check{\Lambda}}(s) = \zeta_\Lambda(s)$ (`Ideal.idealZeta`)
   for monogenic orders in finite products of local fields, and restates Yun's theorem
   (`orderIndexLength`, `monogenicOrder_yun_rationality_functional_eq`) in terms of
   `Ideal.idealZeta`.
2. **Ambient index formula $[\mathcal{O}_0 : \mathcal{O}_n] = q^n$**: proves
   `natCard_ambient_quotient_mainOrder` inductively from $[\mathcal{O}_k : \mathcal{O}_{k+1}] = q$.
3. **Quadratic order bridges and polynomial identifications**: transports the nonsplit orders
   `mainOrder K 𝒪[L] n` (`Fin 1 → L`) and split orders `mainOrder K (𝒪[K] × 𝒪[K]) n`
   (`Fin 2 → K`) into `EtaleOrder.prodIntegerOrder`, verifies $\check{\mathcal{O}}_n \simeq
   \mathcal{O}_n$, proves that `EtaleOrder.monogenicZetaPoly` coincides identically with
   `ramifiedPoly`, `unramifiedPoly`, and `splitPoly` for any monogenic presentation, deduces the
   completed zeta functional equations $\widehat{\zeta}_n(s) = \widehat{\zeta}_n(1 - s)$, and
   specializes to the three concrete $\mathbb{Q}_3$ quadratic witnesses.

## Main declarations

- `Papers.«arxiv-2402.08007».orderIndexLength`,
  `Papers.«arxiv-2402.08007».natCard_quotient_eq_pow_orderIndexLength`: logarithmic index
  exponent $n = \mathrm{length}_{\mathcal{O}_K}(\mathcal{O}_L / \Lambda)$ and quotient-index
  power formula.
- `Papers.«arxiv-2402.08007».monogenicOrder_dualSubmodule_iso_and_zeta_eq`,
  `Papers.«arxiv-2402.08007».monogenicOrder_yun_rationality_functional_eq`: general Section 2
  dual-order equivalence and Yun's rationality and functional equation theorem.
- `Papers.«arxiv-2402.08007».natCard_ambient_quotient_mainOrder`: $[\mathcal{O}_0 :
  \mathcal{O}_n] = q^n$.
- `Papers.«arxiv-2402.08007».nonsplitProdOrder`, `Papers.«arxiv-2402.08007».splitProdOrder`,
  `Papers.«arxiv-2402.08007».nonsplit_mainOrder_rescaled_self_dual`,
  `Papers.«arxiv-2402.08007».split_mainOrder_rescaled_self_dual`: Section 2 dual-order
  isomorphism for the quadratic families $\mathcal{O}_n$.
- `Papers.«arxiv-2402.08007».ramified_monogenicZetaPoly_eq`,
  `Papers.«arxiv-2402.08007».unramified_monogenicZetaPoly_eq`,
  `Papers.«arxiv-2402.08007».split_monogenicZetaPoly_eq`,
  `Papers.«arxiv-2402.08007».nonsplit_mainOrder_completedIdealZeta_functional_eq`,
  `Papers.«arxiv-2402.08007».split_mainOrder_completedIdealZeta_functional_eq`: exact equality
  between Yun's zeta polynomial and $R_n, U_n, S_n$, plus functional equations and triadic
  instantiations.

## Source correspondence

- Section 2 (`isomorphictodual`, `main.tex:217-227`):
  `monogenicOrder_dualSubmodule_iso_and_zeta_eq`, `nonsplit_mainOrder_rescaled_self_dual`,
  `split_mainOrder_rescaled_self_dual`.
- Section 2 (`polynomial`, `main.tex:241-264`): `orderIndexLength`,
  `natCard_quotient_eq_pow_orderIndexLength`, `monogenicOrder_yun_rationality_functional_eq`,
  `ramified_monogenicZetaPoly_eq`, `unramified_monogenicZetaPoly_eq`, `split_monogenicZetaPoly_eq`,
  `nonsplit_mainOrder_completedIdealZeta_functional_eq`,
  `split_mainOrder_completedIdealZeta_functional_eq`.
- Triadic `ℚ_[3]` specializations: `padicThreeRamified_monogenicZetaPoly_eq`,
  `padicThreeUnramified_monogenicZetaPoly_eq`, `padicThreeSplit_monogenicZetaPoly_eq`.
-/

public section

open ValuativeRel IsLocalRing Polynomial

namespace Papers.arxiv_2402_08007

local instance instValuativeExtensionSelfMB (A : Type*) [CommSemiring A] [ValuativeRel A] :
    ValuativeExtension A A where
  vle_iff_vle := Iff.rfl

/-! ### Part 1: General Section 2 bridges to `PaperLib` monogenic duality and zeta theory -/

section GeneralSection2

/-- The logarithmic index exponent $n = \mathrm{length}_{\mathcal{O}_K}(\mathcal{O}_L / \Lambda)$
of an $\mathcal{O}_K$-subalgebra $\Lambda \subseteq \mathcal{O}_L$. -/
noncomputable def orderIndexLength {ι : Type*} {K : Type*} {L : ι → Type*}
    [Field K] [ValuativeRel K] [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, Algebra K (L i)] [∀ i, ValuativeExtension K (L i)]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) : ℕ :=
  (Module.length 𝒪[K] (EtaleOrder.prodIntegerOrder K L ⧸
    Λ.toSubmodule.submoduleOf (EtaleOrder.prodIntegerOrder K L).toSubmodule)).toNat

theorem orderIndexLength_def {ι : Type*} {K : Type*} {L : ι → Type*}
    [Field K] [ValuativeRel K] [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, Algebra K (L i)] [∀ i, ValuativeExtension K (L i)]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) :
    orderIndexLength Λ = (Module.length 𝒪[K] (EtaleOrder.prodIntegerOrder K L ⧸
      Λ.toSubmodule.submoduleOf (EtaleOrder.prodIntegerOrder K L).toSubmodule)).toNat := by rfl

section GeneralSection2Finite

variable {ι : Type*} [Finite ι]
variable {K : Type*} {L : ι → Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

/-- For a monogenic $\mathcal{O}_K$-order $\Lambda = \mathcal{O}_K[\Delta] \subseteq
\mathcal{O}_L$ spanning $\prod_i L_i$, the index $[\mathcal{O}_L : \Lambda]$ equals
$q^{\mathrm{orderIndexLength}\,\Lambda}$. -/
theorem natCard_quotient_eq_pow_orderIndexLength (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    {Δ : ∀ i, L i} (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) :
    Nat.card (EtaleOrder.prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (EtaleOrder.prodIntegerOrder K L).toSubmodule) =
      (Nat.card 𝓀[K]) ^ orderIndexLength Λ := by
  obtain ⟨m, ⟨hm_card, hm_len⟩, _⟩ := EtaleOrder.existsUnique_monogenic_index_pow hΔ (hΛ ▸ hspan)
  have hlen : orderIndexLength Λ = m := by
    rw [orderIndexLength_def, hΛ, hm_len]
    simp
  rw [hlen, hΛ]
  exact hm_card

/-- Dual-order isomorphism $\check{\Lambda} \simeq_\Lambda \Lambda$ and equality of Yun's
submodule zeta function $\zeta_{\Lambda, \check{\Lambda}}(s)$ with `Ideal.idealZeta Λ s` for
any monogenic order $\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$ with respect to a
rescaled self-dual pairing for $\mathcal{O}_L$. -/
theorem monogenicOrder_dualSubmodule_iso_and_zeta_eq [Nonempty ι]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    {Δ : ∀ i, L i} (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) :
    let ℓ₀ := EtaleOrder.topPowerCoord hΔ (hΛ ▸ hspan)
    ∃ c : (∀ i, L i)ˣ,
      (c : ∀ i, L i) ∈ EtaleOrder.prodIntegerOrder K L ∧
      (LinearMap.mulBilinForm (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i))).Nondegenerate ∧
      (LinearMap.mulBilinForm (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i))).dualSubmodule
          (EtaleOrder.prodIntegerOrder K L).toSubmodule =
        (EtaleOrder.prodIntegerOrder K L).toSubmodule ∧
      Nonempty (Subalgebra.dualOrderSubmodule
        (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ ≃ₗ[Λ] Λ) ∧
      ∀ s : ℂ,
        (Summable (fun J : Submodule.finiteIndexSubmodules Λ
              (Subalgebra.dualOrderSubmodule
                (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ) ↦
            ((Nat.card (Subalgebra.dualOrderSubmodule
                (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ ⧸ J.1) : ℂ) ^ s)⁻¹) ↔
          Summable (fun I : Ideal.finiteIndexIdeals Λ ↦ ((Nat.card (Λ ⧸ I.1) : ℂ) ^ s)⁻¹)) ∧
        Submodule.submoduleZeta Λ
          (Subalgebra.dualOrderSubmodule
            (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ) s = Ideal.idealZeta Λ s := by
  classical
  have hn := natCard_quotient_eq_pow_orderIndexLength Λ hΔ hΛ hspan
  obtain ⟨c, hc_mem, -, hB, hOL, -, -, -, -, hIso, hZ⟩ :=
    EtaleOrder.exists_unit_conductor_and_rescaled_self_dual Λ hΔ hΛ hspan hn
  exact ⟨c, hc_mem, hB, hOL, hIso, hZ⟩

end GeneralSection2Finite

section GeneralSection2Fintype

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {K : Type*} {L : ι → Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

/-- Yun's rationality and functional equation theorem for any monogenic $\mathcal{O}_K$-order
$\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$ in a finite local-field product
$\prod_{i \in \iota} L_i$: there is a unique integer polynomial $P \in 1 + X \mathbb{Z}[X]$ of
degree $2 n$ ($n = \mathrm{orderIndexLength}\,\Lambda$) with
$\Delta_{L/K}(s) \zeta_\Lambda(s) = P(q^{-s})$, $\widehat{\zeta}_{\Lambda, n}(s) =
\widehat{\zeta}_{\Lambda, n}(1 - s)$ on $0 < \mathrm{Re}(s) < 1$, and
$(q x^2)^n P((q x)^{-1}) = P(x)$. -/
theorem monogenicOrder_yun_rationality_functional_eq
    (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    {Δ : ∀ i, L i} (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) :
    ∃! P : ℤ[X],
      P.eval 0 = 1 ∧
      P.natDegree = 2 * orderIndexLength Λ ∧
      (∀ s : ℂ, 0 < s.re →
        EtaleOrder.prodEulerDenom K L s * Ideal.idealZeta Λ s =
          Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        EtaleOrder.completedIdealZeta K L Λ (orderIndexLength Λ) s =
          EtaleOrder.completedIdealZeta K L Λ (orderIndexLength Λ) (1 - s)) ∧
      (∀ {E : Type*} [Field E], (Nat.card 𝓀[K] : E) ≠ 0 → ∀ x : E, x ≠ 0 →
        ((Nat.card 𝓀[K] : E) * x ^ 2) ^ orderIndexLength Λ *
            Polynomial.aeval (((Nat.card 𝓀[K] : E) * x)⁻¹) P =
          Polynomial.aeval x P) := by
  have hn := natCard_quotient_eq_pow_orderIndexLength Λ hΔ hΛ hspan
  let P := EtaleOrder.monogenicZetaPoly Λ hΔ hΛ hspan
  refine ⟨P, ⟨EtaleOrder.monogenicZetaPoly_eval_zero Λ hΔ hΛ hspan,
      EtaleOrder.monogenicZetaPoly_natDegree Λ hΔ hΛ hspan hn,
      fun s hs ↦ EtaleOrder.monogenicZetaPoly_spec Λ hΔ hΛ hspan hs,
      fun s hs0 hs1 ↦ EtaleOrder.completedIdealZeta_functional_eq Λ hΔ hΛ hspan hn hs0 hs1,
      fun {E} _ hq x hx ↦ EtaleOrder.monogenicZetaPoly_functional_eq Λ hΔ hΛ hspan hn hq hx⟩,
    fun Q ⟨_, _, hQ_spec, _, _⟩ ↦ ?_⟩
  have hU := EtaleOrder.existsUnique_monogenicZetaPoly Λ hΔ hΛ hspan
  exact (hU.choose_spec.2 Q hQ_spec).trans
    (hU.choose_spec.2 P fun s hs ↦ EtaleOrder.monogenicZetaPoly_spec Λ hΔ hΛ hspan hs).symm

end GeneralSection2Fintype

end GeneralSection2

/-! ### Part 2: Ambient quotient index $[\mathcal{O}_0 : \mathcal{O}_n] = q^n$ -/

section MainOrderQuotientIndex

/-- For any quadratic $\mathcal{O}_K$-algebra $\mathcal{O}_0$ with a rank-2 power basis over
$\mathcal{O}_K$, the index $[\mathcal{O}_0 : \mathcal{O}_n]$ equals $q^n$. -/
theorem natCard_ambient_quotient_mainOrder {K O₀ : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]
    (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Nat.card (O₀ ⧸ (mainOrder K O₀ n).toSubmodule) = (Nat.card 𝓀[K]) ^ n := by
  induction n with
  | zero =>
    have htop : (mainOrder K O₀ 0).toSubmodule = ⊤ := by
      rw [mainOrder_zero]
      ext; simp
    rw [htop, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    let N : Submodule 𝒪[K] O₀ := (mainOrder K O₀ n).toSubmodule
    let P : Submodule 𝒪[K] O₀ := (mainOrder K O₀ (n + 1)).toSubmodule
    have hle : P ≤ N := mainOrder_antitone K O₀ n.le_succ
    have hmul := Submodule.card_quotient_mul_card_quotient N P hle
    let R : Submodule 𝒪[K] (mainOrder K O₀ n) :=
      (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap.range
    let eQ : (mainOrder K O₀ n ⧸ R) ≃ₗ[𝒪[K]] N.map (Submodule.mkQ P) := by
      let f : mainOrder K O₀ n →ₗ[𝒪[K]] N.map (Submodule.mkQ P) :=
        { toFun := fun x ↦ ⟨Submodule.mkQ P x.1, x.1, x.2, rfl⟩
          map_add' := fun x y ↦ Subtype.ext ((Submodule.mkQ P).map_add x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext ((Submodule.mkQ P).map_smul r x.1) }
      have hf_surj : Function.Surjective f := fun ⟨y, x, hx, hxy⟩ ↦
        ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      have hf_ker : LinearMap.ker f = R := by
        ext x
        rw [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
        change Submodule.mkQ P x.1 = 0 ↔ _
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun hxP ↦ ⟨⟨x.1, hxP⟩, rfl⟩, fun ⟨y, hy⟩ ↦ by rw [← hy]; exact y.2⟩
      exact (Submodule.quotEquivOfEq R (LinearMap.ker f) hf_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective f hf_surj)
    have hstep : Nat.card (N.map (Submodule.mkQ P)) = Nat.card 𝓀[K] :=
      (Nat.card_congr eQ.toEquiv).symm.trans (natCard_mainOrder_quotient_succ pb hdim n)
    rw [← hmul, hstep, ih, pow_succ']

end MainOrderQuotientIndex

/-! ### Part 3: Nonsplit quadratic bridge and zeta polynomial identification -/

section NonsplitBridge

section NonsplitBridgeBasic

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Canonical $K$-algebra equivalence $L \simeq_K (\mathrm{Fin}\,1 \to L)$. -/
noncomputable def nonsplitProdEquiv : L ≃ₐ[K] (Fin 1 → L) :=
  (AlgEquiv.funUnique K (Fin 1) L).symm

end NonsplitBridgeBasic

section NonsplitBridgeOrder

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]

/-- Transport of `mainOrder K 𝒪[L] n` into the `Fin 1`-product algebra `Fin 1 → L`. -/
noncomputable def nonsplitProdOrder (n : ℕ) : Subalgebra 𝒪[K] (Fin 1 → L) :=
  (mainOrderNonsplitSubalgebra K L n).map ((nonsplitProdEquiv K L).restrictScalars 𝒪[K]).toAlgHom

lemma nonsplitProdOrder_def (n : ℕ) :
    nonsplitProdOrder K L n =
      (mainOrderNonsplitSubalgebra K L n).map
        ((nonsplitProdEquiv K L).restrictScalars 𝒪[K]).toAlgHom := by rfl

variable {K L}

private noncomputable def nonsplitProdIntegerEquiv :
    𝒪[L] ≃ₗ[𝒪[K]] EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L) where
  toFun x := ⟨nonsplitProdEquiv K L (x : L), fun _ ↦ x.2⟩
  invFun y := ⟨y.1 0, y.2 0⟩
  map_add' x y := Subtype.ext <| by ext i; fin_cases i; rfl
  map_smul' r x := Subtype.ext <| by
    ext i; fin_cases i
    dsimp [nonsplitProdEquiv]
    change ((r • x : 𝒪[L]) : L) = ((r • (x : L) : L))
    rw [Algebra.smul_def, Algebra.smul_def, Subring.coe_mul,
      IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L]
    rfl
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext <| by ext i; fin_cases i; rfl

/-- `nonsplitProdOrder K L n` lies inside `EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L)`. -/
theorem nonsplitProdOrder_le_prodIntegerOrder (n : ℕ) :
    nonsplitProdOrder K L n ≤ EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L) := by
  intro z hz i
  rw [nonsplitProdOrder_def, Subalgebra.mem_map] at hz
  rcases hz with ⟨x, hx, rfl⟩
  rw [mem_mainOrderNonsplitSubalgebra_iff] at hx
  rcases hx with ⟨y, -, rfl⟩
  fin_cases i
  exact y.2

/-- Canonical ring equivalence `mainOrder K 𝒪[L] n ≃+* nonsplitProdOrder K L n`. -/
noncomputable def mainOrderNonsplitProdRingEquiv (n : ℕ) :
    mainOrder K 𝒪[L] n ≃+* nonsplitProdOrder K L n :=
  let f₁ : mainOrder K 𝒪[L] n ≃ₐ[𝒪[K]] mainOrderNonsplitSubalgebra K L n :=
    (Subalgebra.equivMapOfInjective (mainOrder K 𝒪[L] n) (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L)
      Subtype.coe_injective).trans
      (Subalgebra.equivOfEq _ _ (mainOrderNonsplitSubalgebra_def K L n).symm)
  let f₂ : mainOrderNonsplitSubalgebra K L n ≃ₐ[𝒪[K]] nonsplitProdOrder K L n :=
    (Subalgebra.equivMapOfInjective (mainOrderNonsplitSubalgebra K L n)
      ((nonsplitProdEquiv K L).restrictScalars 𝒪[K]).toAlgHom
      (nonsplitProdEquiv K L).injective).trans
      (Subalgebra.equivOfEq _ _ (nonsplitProdOrder_def K L n).symm)
  (f₁.trans f₂).toRingEquiv

/-- The order zeta function of `mainOrder K 𝒪[L] n` equals `Ideal.idealZeta` of
`nonsplitProdOrder K L n`. -/
theorem orderZeta_mainOrder_nonsplit_eq_idealZeta (n : ℕ) (s : ℂ) :
    Ideal.idealZeta (mainOrder K 𝒪[L] n) s = Ideal.idealZeta (nonsplitProdOrder K L n) s :=
  Ideal.idealZeta_congr (mainOrderNonsplitProdRingEquiv n) s

end NonsplitBridgeOrder

section NonsplitBridgeLocalField

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- `nonsplitProdOrder K L n` is generated over `𝒪[K]` by a single integral element. -/
theorem nonsplitProdOrder_exists_monogenic (hdeg : Module.finrank K L = 2) (n : ℕ) :
    ∃ Δ : Fin 1 → L,
      Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L) ∧
      nonsplitProdOrder K L n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 1 → L)) := by
  obtain ⟨_, Δ₀, hΔ₀⟩ := isMonogenicOrder_mainOrder_nonsplit K L hdeg n
  have hmem : nonsplitProdEquiv K L Δ₀ ∈ nonsplitProdOrder K L n := by
    rw [nonsplitProdOrder_def, Subalgebra.mem_map]
    refine ⟨Δ₀, ?_, rfl⟩
    rw [hΔ₀]
    exact Algebra.subset_adjoin rfl
  refine ⟨nonsplitProdEquiv K L Δ₀, nonsplitProdOrder_le_prodIntegerOrder n hmem, ?_⟩
  rw [nonsplitProdOrder_def, hΔ₀, AlgHom.map_adjoin_singleton]
  rfl

/-- `nonsplitProdOrder K L n` spans `Fin 1 → L` over `K`. -/
theorem span_nonsplitProdOrder_eq_top (hdeg : Module.finrank K L = 2) (n : ℕ) :
    Submodule.span K (nonsplitProdOrder K L n : Set (Fin 1 → L)) = ⊤ := by
  have hord := isOrder_mainOrder_nonsplit K L hdeg n
  rw [TauCeti.IntegralOrder.isOrder_iff] at hord
  rw [eq_top_iff]
  intro y _
  have hy₀ : ((nonsplitProdEquiv K L).symm y) ∈
      Submodule.span K (mainOrderNonsplitSubalgebra K L n : Set L) := by
    rw [hord.2]; exact Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem hy₀
    (f := (nonsplitProdEquiv K L).toLinearMap)
  rw [LinearMap.map_span] at hmap
  have heq : nonsplitProdEquiv K L '' (mainOrderNonsplitSubalgebra K L n : Set L) =
      (nonsplitProdOrder K L n : Set (Fin 1 → L)) := by
    ext z
    rw [nonsplitProdOrder_def]
    simp only [Set.mem_image, SetLike.mem_coe, Subalgebra.mem_map]
    rfl
  simpa [heq] using hmap

/-- The quotient index `[𝒪_L : 𝒪_n]` inside `Fin 1 → L` equals `q ^ n`. -/
theorem natCard_prodIntegerOrder_quotient_nonsplitProdOrder (hdeg : Module.finrank K L = 2)
    (n : ℕ) :
    Nat.card (EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L) ⧸
        (nonsplitProdOrder K L n).toSubmodule.submoduleOf
          (EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L)).toSubmodule) =
      (Nat.card 𝓀[K]) ^ n := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  let e : 𝒪[L] ≃ₗ[𝒪[K]] EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L) :=
    nonsplitProdIntegerEquiv
  have hmap : Submodule.map e.toLinearMap (mainOrder K 𝒪[L] n).toSubmodule =
      (nonsplitProdOrder K L n).toSubmodule.submoduleOf
        (EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L)).toSubmodule := by
    ext y
    rw [Submodule.mem_map]
    change (∃ x ∈ mainOrder K 𝒪[L] n, e x = y) ↔ y.1 ∈ nonsplitProdOrder K L n
    rw [nonsplitProdOrder_def, Subalgebra.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : L), mem_mainOrderNonsplitSubalgebra_iff.mpr ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w, hw, hwy⟩
      rw [mem_mainOrderNonsplitSubalgebra_iff] at hw
      rcases hw with ⟨x, hx, rfl⟩
      refine ⟨x, hx, Subtype.ext ?_⟩
      ext i; fin_cases i
      exact congrFun hwy 0
  let eQ := Submodule.Quotient.equiv (mainOrder K 𝒪[L] n).toSubmodule
    ((nonsplitProdOrder K L n).toSubmodule.submoduleOf
      (EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L)).toSubmodule) e hmap
  exact (Nat.card_congr eQ.toEquiv).symm.trans (natCard_ambient_quotient_mainOrder pb hdim n)

/-- On `Fin 1 → L`, `EtaleOrder.prodEulerDenom` agrees with `nonsplitEulerFactor K L s`. -/
theorem prodEulerDenom_fin_one_eq_nonsplitEulerFactor (s : ℂ) :
    EtaleOrder.prodEulerDenom K (fun _ : Fin 1 ↦ L) s = nonsplitEulerFactor K L s := by
  rw [EtaleOrder.prodEulerDenom_def, Fin.prod_univ_one, nonsplitEulerFactor_def]

/-- Section 2 dual-order isomorphism (`\check{𝒪}_n ≃_{𝒪_n} 𝒪_n`) and dual-module zeta
coincidence for the nonsplit quadratic family `nonsplitProdOrder K L n`. -/
theorem nonsplit_mainOrder_rescaled_self_dual (hdeg : Module.finrank K L = 2) (n : ℕ)
    {Δ : Fin 1 → L} (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L))
    (hΛ : nonsplitProdOrder K L n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 1 → L))) :
    let hspan := span_nonsplitProdOrder_eq_top hdeg n
    let ℓ₀ := EtaleOrder.topPowerCoord hΔ (hΛ ▸ hspan)
    ∃ c : (Fin 1 → L)ˣ,
      (c : Fin 1 → L) ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L) ∧
      (LinearMap.mulBilinForm (LinearMap.rescaledLinearForm ℓ₀ (c : Fin 1 → L))).dualSubmodule
          (EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L)).toSubmodule =
        (EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L)).toSubmodule ∧
      Nonempty (Subalgebra.dualOrderSubmodule
        (LinearMap.rescaledLinearForm ℓ₀ (c : Fin 1 → L)) (nonsplitProdOrder K L n) ≃ₗ[
          nonsplitProdOrder K L n] nonsplitProdOrder K L n) ∧
      ∀ s : ℂ,
        Submodule.submoduleZeta (nonsplitProdOrder K L n)
          (Subalgebra.dualOrderSubmodule
            (LinearMap.rescaledLinearForm ℓ₀ (c : Fin 1 → L)) (nonsplitProdOrder K L n)) s =
          Ideal.idealZeta (mainOrder K 𝒪[L] n) s := by
  intro hspan ℓ₀
  obtain ⟨c, hc_mem, -, hOL, hIso, hZ⟩ :=
    monogenicOrder_dualSubmodule_iso_and_zeta_eq (nonsplitProdOrder K L n) hΔ hΛ hspan
  refine ⟨c, hc_mem, hOL, hIso, fun s ↦ ?_⟩
  rw [(hZ s).2, ← orderZeta_mainOrder_nonsplit_eq_idealZeta n s]

/-- Identification of Yun's `EtaleOrder.monogenicZetaPoly` with `ramifiedPoly` in the ramified
quadratic case ($e(L/K) = 2$). -/
theorem ramified_monogenicZetaPoly_eq (hdeg : Module.finrank K L = 2)
    (hram : TauCeti.ramificationIndex K L = 2) (n : ℕ) {Δ : Fin 1 → L}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L))
    (hΛ : nonsplitProdOrder K L n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 1 → L))) :
    EtaleOrder.monogenicZetaPoly (nonsplitProdOrder K L n) hΔ hΛ
        (span_nonsplitProdOrder_eq_top hdeg n) =
      ramifiedPoly (Nat.card 𝓀[K]) n := by
  have hU := EtaleOrder.existsUnique_monogenicZetaPoly (nonsplitProdOrder K L n) hΔ hΛ
    (span_nonsplitProdOrder_eq_top hdeg n)
  have hspec : ∀ s : ℂ, 0 < s.re →
      EtaleOrder.prodEulerDenom K (fun _ : Fin 1 ↦ L) s *
          Ideal.idealZeta (nonsplitProdOrder K L n) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (ramifiedPoly (Nat.card 𝓀[K]) n) :=
    fun s hs ↦ by
      rw [prodEulerDenom_fin_one_eq_nonsplitEulerFactor, nonsplitEulerFactor_def,
        quadratic_inertiaDegree_of_ramified hdeg hram, Nat.cast_one, neg_one_mul,
        ← orderZeta_mainOrder_nonsplit_eq_idealZeta n s]
      exact ramified_orderZeta_solution hdeg hram n hs
  exact (hU.choose_spec.2 (ramifiedPoly (Nat.card 𝓀[K]) n) hspec).symm

/-- Identification of Yun's `EtaleOrder.monogenicZetaPoly` with `unramifiedPoly` in the
unramified quadratic case ($e(L/K) = 1$). -/
theorem unramified_monogenicZetaPoly_eq (hdeg : Module.finrank K L = 2)
    (hunram : TauCeti.ramificationIndex K L = 1) (n : ℕ) {Δ : Fin 1 → L}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 1 ↦ L))
    (hΛ : nonsplitProdOrder K L n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 1 → L))) :
    EtaleOrder.monogenicZetaPoly (nonsplitProdOrder K L n) hΔ hΛ
        (span_nonsplitProdOrder_eq_top hdeg n) =
      unramifiedPoly (Nat.card 𝓀[K]) n := by
  have hU := EtaleOrder.existsUnique_monogenicZetaPoly (nonsplitProdOrder K L n) hΔ hΛ
    (span_nonsplitProdOrder_eq_top hdeg n)
  have hspec : ∀ s : ℂ, 0 < s.re →
      EtaleOrder.prodEulerDenom K (fun _ : Fin 1 ↦ L) s *
          Ideal.idealZeta (nonsplitProdOrder K L n) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (unramifiedPoly (Nat.card 𝓀[K]) n) :=
    fun s hs ↦ by
      rw [prodEulerDenom_fin_one_eq_nonsplitEulerFactor, nonsplitEulerFactor_def,
        quadratic_inertiaDegree_of_unramified hdeg hunram, Nat.cast_ofNat,
        ← orderZeta_mainOrder_nonsplit_eq_idealZeta n s]
      exact unramified_orderZeta_solution hdeg hunram n hs
  exact (hU.choose_spec.2 (unramifiedPoly (Nat.card 𝓀[K]) n) hspec).symm

/-- Critical-strip functional equation $\widehat{\zeta}_n(s) = \widehat{\zeta}_n(1 - s)$ for the
nonsplit quadratic family `mainOrder K 𝒪[L] n` ($0 < \mathrm{Re}(s) < 1$). -/
theorem nonsplit_mainOrder_completedIdealZeta_functional_eq (hdeg : Module.finrank K L = 2)
    (n : ℕ) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * s) * nonsplitEulerFactor K L s *
        Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
      (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * (1 - s)) * nonsplitEulerFactor K L (1 - s) *
        Ideal.idealZeta (mainOrder K 𝒪[L] n) (1 - s) := by
  obtain ⟨Δ, hΔ, hΛ⟩ := nonsplitProdOrder_exists_monogenic hdeg n
  have hn := natCard_prodIntegerOrder_quotient_nonsplitProdOrder hdeg n
  have hfeq := EtaleOrder.completedIdealZeta_functional_eq (nonsplitProdOrder K L n) hΔ hΛ
    (span_nonsplitProdOrder_eq_top hdeg n) hn hs₀ hs₁
  simpa only [EtaleOrder.completedIdealZeta_def, prodEulerDenom_fin_one_eq_nonsplitEulerFactor,
    ← orderZeta_mainOrder_nonsplit_eq_idealZeta] using hfeq

end NonsplitBridgeLocalField

end NonsplitBridge

/-! ### Part 4: Split quadratic bridge and zeta polynomial identification -/

section SplitBridge

section SplitBridgeBasic

variable (K : Type*) [Field K]

/-- Canonical $K$-algebra equivalence $(K \times K) \simeq_K (\mathrm{Fin}\,2 \to K)$. -/
noncomputable def splitProdEquiv : (K × K) ≃ₐ[K] (Fin 2 → K) where
  toFun x := ![x.1, x.2]
  invFun y := (y 0, y 1)
  left_inv x := Prod.ext rfl rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  map_mul' x y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  commutes' r := by ext i; fin_cases i <;> simp

end SplitBridgeBasic

section SplitBridgeInteger

variable {K : Type*} [Field K] [ValuativeRel K]

private noncomputable def splitProdIntegerEquiv :
    (𝒪[K] × 𝒪[K]) ≃ₗ[𝒪[K]] EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K) where
  toFun x := ⟨splitProdEquiv K ((x.1 : K), (x.2 : K)), fun i ↦ by
    fin_cases i
    · exact x.1.2
    · exact x.2.2⟩
  invFun y := (⟨y.1 0, y.2 0⟩, ⟨y.1 1, y.2 1⟩)
  map_add' x y := Subtype.ext <| by ext i; fin_cases i <;> simp [splitProdEquiv]
  map_smul' r x := Subtype.ext <| by
    ext i; fin_cases i
    · change ((r • x.1 : 𝒪[K]) : K) = algebraMap 𝒪[K] K r * (x.1 : K)
      rw [Algebra.smul_def, Subring.coe_mul]; rfl
    · change ((r • x.2 : 𝒪[K]) : K) = algebraMap 𝒪[K] K r * (x.2 : K)
      rw [Algebra.smul_def, Subring.coe_mul]; rfl
  left_inv x := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv y := Subtype.ext <| by ext i; fin_cases i <;> rfl

end SplitBridgeInteger

section SplitBridgeLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Transport of `mainOrder K (𝒪[K] × 𝒪[K]) n` into `Fin 2 → K`. -/
noncomputable def splitProdOrder (n : ℕ) : Subalgebra 𝒪[K] (Fin 2 → K) :=
  (mainOrderSplitSubalgebra K n).map ((splitProdEquiv K).restrictScalars 𝒪[K]).toAlgHom

lemma splitProdOrder_def (n : ℕ) :
    splitProdOrder K n =
      (mainOrderSplitSubalgebra K n).map ((splitProdEquiv K).restrictScalars 𝒪[K]).toAlgHom := by
  rfl

variable {K}

/-- `splitProdOrder K n` lies inside `EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K)`. -/
theorem splitProdOrder_le_prodIntegerOrder (n : ℕ) :
    splitProdOrder K n ≤ EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K) := by
  intro z hz i
  rw [splitProdOrder_def, Subalgebra.mem_map] at hz
  rcases hz with ⟨x, hx, rfl⟩
  rw [mem_mainOrderSplitSubalgebra_iff] at hx
  rcases hx with ⟨⟨a, b⟩, -, rfl⟩
  fin_cases i
  · exact a.2
  · exact b.2

/-- `splitProdOrder K n` is generated over `𝒪[K]` by a single integral element. -/
theorem splitProdOrder_exists_monogenic (n : ℕ) :
    ∃ Δ : Fin 2 → K,
      Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K) ∧
      splitProdOrder K n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 2 → K)) := by
  obtain ⟨_, Δ₀, hΔ₀⟩ := isMonogenicOrder_mainOrder_split K n
  have hmem : splitProdEquiv K Δ₀ ∈ splitProdOrder K n := by
    rw [splitProdOrder_def, Subalgebra.mem_map]
    refine ⟨Δ₀, ?_, rfl⟩
    rw [hΔ₀]
    exact Algebra.subset_adjoin rfl
  refine ⟨splitProdEquiv K Δ₀, splitProdOrder_le_prodIntegerOrder n hmem, ?_⟩
  rw [splitProdOrder_def, hΔ₀, AlgHom.map_adjoin_singleton]
  rfl

/-- `splitProdOrder K n` spans `Fin 2 → K` over `K`. -/
theorem span_splitProdOrder_eq_top (n : ℕ) :
    Submodule.span K (splitProdOrder K n : Set (Fin 2 → K)) = ⊤ := by
  have hord := isOrder_mainOrder_split K n
  rw [TauCeti.IntegralOrder.isOrder_iff] at hord
  rw [eq_top_iff]
  intro y _
  have hy₀ : ((splitProdEquiv K).symm y) ∈
      Submodule.span K (mainOrderSplitSubalgebra K n : Set (K × K)) := by
    rw [hord.2]; exact Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem hy₀ (f := (splitProdEquiv K).toLinearMap)
  rw [LinearMap.map_span] at hmap
  have heq : splitProdEquiv K '' (mainOrderSplitSubalgebra K n : Set (K × K)) =
      (splitProdOrder K n : Set (Fin 2 → K)) := by
    ext z
    rw [splitProdOrder_def]
    simp only [Set.mem_image, SetLike.mem_coe, Subalgebra.mem_map]
    rfl
  simpa [heq] using hmap

/-- The quotient index `[𝒪_K × 𝒪_K : 𝒪_n]` inside `Fin 2 → K` equals `q ^ n`. -/
theorem natCard_prodIntegerOrder_quotient_splitProdOrder (n : ℕ) :
    Nat.card (EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K) ⧸
        (splitProdOrder K n).toSubmodule.submoduleOf
          (EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K)).toSubmodule) =
      (Nat.card 𝓀[K]) ^ n := by
  let e : (𝒪[K] × 𝒪[K]) ≃ₗ[𝒪[K]] EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K) :=
    splitProdIntegerEquiv
  have hmap : Submodule.map e.toLinearMap (mainOrder K (𝒪[K] × 𝒪[K]) n).toSubmodule =
      (splitProdOrder K n).toSubmodule.submoduleOf
        (EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K)).toSubmodule := by
    ext y
    rw [Submodule.mem_map]
    change (∃ x ∈ mainOrder K (𝒪[K] × 𝒪[K]) n, e x = y) ↔ y.1 ∈ splitProdOrder K n
    rw [splitProdOrder_def, Subalgebra.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hx, rfl⟩
      exact ⟨((a : K), (b : K)),
        (mem_mainOrderSplitSubalgebra_iff K).mpr ⟨(a, b), hx, rfl⟩, rfl⟩
    · rintro ⟨w, hw, hwy⟩
      rw [mem_mainOrderSplitSubalgebra_iff] at hw
      rcases hw with ⟨x, hx, rfl⟩
      refine ⟨x, hx, Subtype.ext ?_⟩
      ext i; fin_cases i
      · exact congrFun hwy 0
      · exact congrFun hwy 1
  let eQ := Submodule.Quotient.equiv (mainOrder K (𝒪[K] × 𝒪[K]) n).toSubmodule
    ((splitProdOrder K n).toSubmodule.submoduleOf
      (EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K)).toSubmodule) e hmap
  exact (Nat.card_congr eQ.toEquiv).symm.trans
    (natCard_ambient_quotient_mainOrder (splitPowerBasis K) (splitPowerBasis_dim K) n)

/-- Canonical ring equivalence `mainOrder K (𝒪[K] × 𝒪[K]) n ≃+* splitProdOrder K n`. -/
noncomputable def mainOrderSplitProdRingEquiv (n : ℕ) :
    mainOrder K (𝒪[K] × 𝒪[K]) n ≃+* splitProdOrder K n :=
  let f₂ : mainOrderSplitSubalgebra K n ≃ₐ[𝒪[K]] splitProdOrder K n :=
    (Subalgebra.equivMapOfInjective (mainOrderSplitSubalgebra K n)
      ((splitProdEquiv K).restrictScalars 𝒪[K]).toAlgHom
      (splitProdEquiv K).injective).trans
      (Subalgebra.equivOfEq _ _ (splitProdOrder_def K n).symm)
  ((mainOrderSplitSubalgebraEquiv K n).trans f₂).toRingEquiv

/-- The order zeta function of `mainOrder K (𝒪[K] × 𝒪[K]) n` equals `Ideal.idealZeta` of
`splitProdOrder K n`. -/
theorem orderZeta_mainOrder_split_eq_idealZeta (n : ℕ) (s : ℂ) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s = Ideal.idealZeta (splitProdOrder K n) s :=
  Ideal.idealZeta_congr (mainOrderSplitProdRingEquiv n) s

/-- On `Fin 2 → K`, `EtaleOrder.prodEulerDenom` agrees with `splitEulerFactor K s`. -/
theorem prodEulerDenom_fin_two_eq_splitEulerFactor (s : ℂ) :
    EtaleOrder.prodEulerDenom K (fun _ : Fin 2 ↦ K) s = splitEulerFactor K s := by
  have hf1 : TauCeti.inertiaDegree K K = 1 :=
    (TauCeti.inertiaDegree_def K K).trans (Module.finrank_self 𝓀[K])
  rw [EtaleOrder.prodEulerDenom_def, Fin.prod_univ_two, hf1, Nat.cast_one, neg_one_mul, ← sq,
    splitEulerFactor_def]

/-- Section 2 dual-order isomorphism (`\check{𝒪}_n ≃_{𝒪_n} 𝒪_n`) and dual-module zeta
coincidence for the split quadratic family `splitProdOrder K n`. -/
theorem split_mainOrder_rescaled_self_dual (n : ℕ) {Δ : Fin 2 → K}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K))
    (hΛ : splitProdOrder K n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 2 → K))) :
    let hspan := span_splitProdOrder_eq_top n
    let ℓ₀ := EtaleOrder.topPowerCoord hΔ (hΛ ▸ hspan)
    ∃ c : (Fin 2 → K)ˣ,
      (c : Fin 2 → K) ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K) ∧
      (LinearMap.mulBilinForm (LinearMap.rescaledLinearForm ℓ₀ (c : Fin 2 → K))).dualSubmodule
          (EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K)).toSubmodule =
        (EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K)).toSubmodule ∧
      Nonempty (Subalgebra.dualOrderSubmodule
        (LinearMap.rescaledLinearForm ℓ₀ (c : Fin 2 → K)) (splitProdOrder K n) ≃ₗ[
          splitProdOrder K n] splitProdOrder K n) ∧
      ∀ s : ℂ,
        Submodule.submoduleZeta (splitProdOrder K n)
          (Subalgebra.dualOrderSubmodule
            (LinearMap.rescaledLinearForm ℓ₀ (c : Fin 2 → K)) (splitProdOrder K n)) s =
          Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s := by
  intro hspan ℓ₀
  obtain ⟨c, hc_mem, -, hOL, hIso, hZ⟩ :=
    monogenicOrder_dualSubmodule_iso_and_zeta_eq (splitProdOrder K n) hΔ hΛ hspan
  refine ⟨c, hc_mem, hOL, hIso, fun s ↦ ?_⟩
  rw [(hZ s).2, ← orderZeta_mainOrder_split_eq_idealZeta n s]

/-- Identification of Yun's `EtaleOrder.monogenicZetaPoly` with `splitPoly` in the split quadratic
case ($\mathcal{O}_0 = \mathcal{O}_K \times \mathcal{O}_K$). -/
theorem split_monogenicZetaPoly_eq (n : ℕ) {Δ : Fin 2 → K}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder K (fun _ : Fin 2 ↦ K))
    (hΛ : splitProdOrder K n = Algebra.adjoin 𝒪[K] ({Δ} : Set (Fin 2 → K))) :
    EtaleOrder.monogenicZetaPoly (splitProdOrder K n) hΔ hΛ (span_splitProdOrder_eq_top n) =
      splitPoly (Nat.card 𝓀[K]) n := by
  have hU := EtaleOrder.existsUnique_monogenicZetaPoly (splitProdOrder K n) hΔ hΛ
    (span_splitProdOrder_eq_top n)
  have hspec : ∀ s : ℂ, 0 < s.re →
      EtaleOrder.prodEulerDenom K (fun _ : Fin 2 ↦ K) s *
          Ideal.idealZeta (splitProdOrder K n) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (splitPoly (Nat.card 𝓀[K]) n) :=
    fun s hs ↦ by
      rw [prodEulerDenom_fin_two_eq_splitEulerFactor, splitEulerFactor_def,
        ← orderZeta_mainOrder_split_eq_idealZeta n s]
      exact split_orderZeta_solution K n hs
  exact (hU.choose_spec.2 (splitPoly (Nat.card 𝓀[K]) n) hspec).symm

/-- Critical-strip functional equation $\widehat{\zeta}_n(s) = \widehat{\zeta}_n(1 - s)$ for the
split quadratic family `mainOrder K (𝒪[K] × 𝒪[K]) n` ($0 < \mathrm{Re}(s) < 1$). -/
theorem split_mainOrder_completedIdealZeta_functional_eq (n : ℕ) {s : ℂ} (hs₀ : 0 < s.re)
    (hs₁ : s.re < 1) :
    (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * s) * splitEulerFactor K s *
        Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s =
      (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * (1 - s)) * splitEulerFactor K (1 - s) *
        Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) (1 - s) := by
  obtain ⟨Δ, hΔ, hΛ⟩ := splitProdOrder_exists_monogenic (K := K) n
  have hn := natCard_prodIntegerOrder_quotient_splitProdOrder (K := K) n
  have hfeq := EtaleOrder.completedIdealZeta_functional_eq (splitProdOrder K n) hΔ hΛ
    (span_splitProdOrder_eq_top n) hn hs₀ hs₁
  simpa only [EtaleOrder.completedIdealZeta_def, prodEulerDenom_fin_two_eq_splitEulerFactor,
    ← orderZeta_mainOrder_split_eq_idealZeta] using hfeq

end SplitBridgeLocalField

end SplitBridge

/-! ### Part 5: Concrete $\mathbb{Q}_3$ specializations of `EtaleOrder.monogenicZetaPoly` -/

section TriadicPolyIdentifications

local instance instFactPrimeThreeMB : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- For the concrete ramified quadratic orders over `ℚ_[3](√3)`, Yun's zeta polynomial equals
`ramifiedPoly 3 n`. -/
theorem padicThreeRamified_monogenicZetaPoly_eq (n : ℕ) {Δ : Fin 1 → PadicThreeRamified}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ PadicThreeRamified))
    (hΛ : nonsplitProdOrder ℚ_[3] PadicThreeRamified n =
      Algebra.adjoin 𝒪[ℚ_[3]] ({Δ} : Set (Fin 1 → PadicThreeRamified))) :
    EtaleOrder.monogenicZetaPoly (nonsplitProdOrder ℚ_[3] PadicThreeRamified n) hΔ hΛ
        (span_nonsplitProdOrder_eq_top finrank_padicThreeRamified n) =
      ramifiedPoly 3 n := by
  rw [ramified_monogenicZetaPoly_eq finrank_padicThreeRamified
    ramificationIndex_padicThreeRamified n hΔ hΛ, Padic.natCard_residueField]

/-- For the concrete unramified quadratic orders over `ℚ_[3](√(-1))`, Yun's zeta polynomial
equals `unramifiedPoly 3 n`. -/
theorem padicThreeUnramified_monogenicZetaPoly_eq (n : ℕ) {Δ : Fin 1 → PadicThreeUnramified}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ PadicThreeUnramified))
    (hΛ : nonsplitProdOrder ℚ_[3] PadicThreeUnramified n =
      Algebra.adjoin 𝒪[ℚ_[3]] ({Δ} : Set (Fin 1 → PadicThreeUnramified))) :
    EtaleOrder.monogenicZetaPoly (nonsplitProdOrder ℚ_[3] PadicThreeUnramified n) hΔ hΛ
        (span_nonsplitProdOrder_eq_top finrank_padicThreeUnramified n) =
      unramifiedPoly 3 n := by
  rw [unramified_monogenicZetaPoly_eq finrank_padicThreeUnramified
    ramificationIndex_padicThreeUnramified n hΔ hΛ, Padic.natCard_residueField]

/-- For the concrete split quadratic orders `𝒪_n ⊆ 𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]`, Yun's zeta
polynomial equals `splitPoly 3 n`. -/
theorem padicThreeSplit_monogenicZetaPoly_eq (n : ℕ) {Δ : Fin 2 → ℚ_[3]}
    (hΔ : Δ ∈ EtaleOrder.prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3]))
    (hΛ : splitProdOrder ℚ_[3] n = Algebra.adjoin 𝒪[ℚ_[3]] ({Δ} : Set (Fin 2 → ℚ_[3]))) :
    EtaleOrder.monogenicZetaPoly (splitProdOrder ℚ_[3] n) hΔ hΛ
        (span_splitProdOrder_eq_top n) =
      splitPoly 3 n := by
  rw [split_monogenicZetaPoly_eq n hΔ hΛ, Padic.natCard_residueField]

end TriadicPolyIdentifications

end Papers.arxiv_2402_08007
