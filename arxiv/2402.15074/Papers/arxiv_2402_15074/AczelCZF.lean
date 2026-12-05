module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v1),
   https://arxiv.org/abs/2402.15074v1, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15074.IterativeSets

/-!
# Aczel's Constructive `CZF` Interpretation and Subuniverse Model Transfer in `𝕍`

This module formalizes Aczel's propositions-as-types interpretation of all eight axioms and
schemata of `CZF` on `IterativeSet U` over any `TarskiUniverse.{u, v} U`, together with
relativized `CZF` satisfaction `IsCZFModelV` and subuniverse model transfer
`isCZFModelV_uniIterSet`, following Sections 3.1–3.2 of Yuta Takahashi, *Interpretation of
Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe* (`arXiv:2402.15074v1`).

## Main declarations
* `Papers.arxiv_2402_15074.bisimCode`, `Papers.arxiv_2402_15074.memCode`,
  `Papers.arxiv_2402_15074.sepByCode`, `Papers.arxiv_2402_15074.CZFFormula.IsRestricted`,
  `Papers.arxiv_2402_15074.czfRestrictedCode`
* `Papers.arxiv_2402_15074.czfPairingV`, `Papers.arxiv_2402_15074.czfUnionV`,
  `Papers.arxiv_2402_15074.czfInfinityV`, `Papers.arxiv_2402_15074.czfExtensionalityV`,
  `Papers.arxiv_2402_15074.czfSetInductionV`, `Papers.arxiv_2402_15074.czfRestrictedSepV`,
  `Papers.arxiv_2402_15074.czfSubsetCollectionV`,
  `Papers.arxiv_2402_15074.czfStrongCollectionV`
* `Papers.arxiv_2402_15074.czfInterpIn`, `Papers.arxiv_2402_15074.IsCZFModelV`,
  `Papers.arxiv_2402_15074.embedIterSet`, `Papers.arxiv_2402_15074.uniIterSet`,
  `Papers.arxiv_2402_15074.isCZFModelV_uniIterSet`

## Source correspondence
* `mahlo_czf_final.tex`, lines 520–563, 588, 798–820, 901–921.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

universe u v w
open TarskiUniverse

/-- Bi-implication shorthand `(φ → ψ) ∧ (ψ → φ)` on `CZFFormula n`. -/
@[expose] def CZFFormula.iff {n : ℕ} (φ ψ : CZFFormula n) : CZFFormula n :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Variable renaming along `σ : Fin m → Fin n` on `CZFFormula`. -/
@[expose] def CZFFormula.rename : {m n : ℕ} → (Fin m → Fin n) → CZFFormula m → CZFFormula n
  | _, _, σ, .eq i j => .eq (σ i) (σ j)
  | _, _, σ, .mem i j => .mem (σ i) (σ j)
  | _, _, _, .bot => .bot
  | _, _, σ, .conj φ ψ => .conj (φ.rename σ) (ψ.rename σ)
  | _, _, σ, .disj φ ψ => .disj (φ.rename σ) (ψ.rename σ)
  | _, _, σ, .imp φ ψ => .imp (φ.rename σ) (ψ.rename σ)
  | _, _, σ, .ball i φ => .ball (σ i) (φ.rename (Fin.cases 0 (Fin.succ ∘ σ)))
  | _, _, σ, .bex i φ => .bex (σ i) (φ.rename (Fin.cases 0 (Fin.succ ∘ σ)))
  | _, _, σ, .all φ => .all (φ.rename (Fin.cases 0 (Fin.succ ∘ σ)))
  | _, _, σ, .ex φ => .ex (φ.rename (Fin.cases 0 (Fin.succ ∘ σ)))

/-- Restricted ($\Delta_0$) predicate on `CZFFormula n`, holding iff no `.all` or `.ex` occurs. -/
@[expose] def CZFFormula.IsRestricted : {n : ℕ} → CZFFormula n → Prop
  | _, .eq _ _ | _, .mem _ _ | _, .bot => True
  | _, .conj φ ψ | _, .disj φ ψ | _, .imp φ ψ => φ.IsRestricted ∧ ψ.IsRestricted
  | _, .ball _ φ | _, .bex _ φ => φ.IsRestricted
  | _, .all _ | _, .ex _ => False

/-- First-order `CZF` Pairing sentence. -/
@[expose] def czfPairingSentence : CZFFormula 0 :=
  .all (.all (.ex (.all (.iff (.mem 0 1) (.disj (.eq 0 3) (.eq 0 2))))))
/-- First-order `CZF` Union sentence. -/
@[expose] def czfUnionSentence : CZFFormula 0 :=
  .all (.ex (.all (.iff (.mem 0 1) (.bex 2 (.mem 1 0)))))
/-- First-order `CZF` Infinity sentence. -/
@[expose] def czfInfinitySentence : CZFFormula 0 :=
  .ex (.conj (.ex (.mem 0 1)) (.ball 0 (.bex 1 (.mem 1 0))))
/-- First-order `CZF` Extensionality sentence. -/
@[expose] def czfExtensionalitySentence : CZFFormula 0 :=
  .all (.all (.imp (.all (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
/-- First-order `CZF` Set Induction formula. -/
@[expose] def czfSetInductionFormula {n : ℕ} (φ : CZFFormula (n + 1)) : CZFFormula n :=
  .imp (.all (.imp (.ball 0 (φ.rename (Fin.cases 0 fun k ↦ k.succ.succ))) φ)) (.all φ)
/-- First-order `CZF` Restricted Separation formula. -/
@[expose] def czfRestrictedSepFormula {n : ℕ} (φ : CZFFormula (n + 1)) : CZFFormula n :=
  .all (.ex (.all (.iff (.mem 0 1)
    (.conj (.mem 0 2) (φ.rename (Fin.cases 0 fun k ↦ k.succ.succ.succ))))))
/-- First-order `CZF` Subset Collection formula. -/
@[expose] def czfSubsetCollectionFormula {n : ℕ} (ψ : CZFFormula (n + 3)) : CZFFormula n :=
  let sub {m : ℕ} (iy ix iu : Fin m) (ir : Fin n → Fin m) : Fin (n + 3) → Fin m :=
    Fin.cases iy (Fin.cases ix (Fin.cases iu ir))
  .all (.all (.ex (.all (.imp
    (.ball 3 (.bex 3 (ψ.rename (sub 0 1 2 fun k ↦ k.succ.succ.succ.succ.succ.succ))))
    (.bex 1 (.conj
      (.ball 4 (.bex 1 (ψ.rename (sub 0 1 3 fun k ↦ k.succ.succ.succ.succ.succ.succ.succ))))
      (.ball 0 (.bex 5 (ψ.rename (sub 1 0 3 fun k ↦ k.succ.succ.succ.succ.succ.succ.succ))))))))))
/-- First-order `CZF` Strong Collection formula. -/
@[expose] def czfStrongCollectionFormula {n : ℕ} (ψ : CZFFormula (n + 2)) : CZFFormula n :=
  let sub {m : ℕ} (iy ix : Fin m) (ir : Fin n → Fin m) : Fin (n + 2) → Fin m :=
    Fin.cases iy (Fin.cases ix ir)
  .all (.imp (.ball 0 (.ex (ψ.rename (sub 0 1 fun k ↦ k.succ.succ.succ))))
    (.ex (.conj (.ball 1 (.bex 1 (ψ.rename (sub 0 1 fun k ↦ k.succ.succ.succ.succ))))
      (.ball 0 (.bex 2 (ψ.rename (sub 1 0 fun k ↦ k.succ.succ.succ.succ)))))))

section ConstructiveCZF
variable {U : Type v} [TarskiUniverse.{u, v} U]

/-! ### 1. Small Universe Codes and Constructive `CZF` Axioms on `IterativeSet U` -/

private def prodCode (a b : U) : U := sigmaCode a (fun _ ↦ b)
private def prodCodeEquiv (a b : U) : El (prodCode a b) ≃ El a × El b :=
  (sigmaEquiv a (fun _ ↦ b)).trans (Equiv.sigmaEquivProd (El a) (El b))
private def finCasesBisim {U' : Type*} [TarskiUniverse.{u, _} U'] {n : ℕ}
    {α₁ α₂ : IterativeSet U'} {ρ₁ ρ₂ : Fin n → IterativeSet U'} (h₀ : BisimType α₁ α₂)
    (hρ : ∀ i : Fin n, BisimType (ρ₁ i) (ρ₂ i)) :
    ∀ m : Fin (n + 1), BisimType (Fin.cases α₁ ρ₁ m) (Fin.cases α₂ ρ₂ m) := Fin.cases h₀ hρ
private def memType_congr_both {U' : Type*} [TarskiUniverse.{u, _} U']
    {x₁ x₂ y₁ y₂ : IterativeSet U'} (hx : BisimType x₁ x₂) (hy : BisimType y₁ y₂) :
    MemType x₁ y₁ → MemType x₂ y₂ :=
  fun hm ↦ memType_of_bisimType_right hy _ (memType_of_bisimType_left hx hm)

/-- Small `TarskiUniverse` code for constructive bisimulation `BisimType α β`. -/
def bisimCode : IterativeSet U → IterativeSet U → U
  | ⟨a, f⟩, ⟨b, g⟩ =>
    prodCode (piCode a fun x ↦ sigmaCode b fun y ↦ bisimCode (f x) (g y))
      (piCode b fun y ↦ sigmaCode a fun x ↦ bisimCode (f x) (g y))

/-- Decoding equivalence `El (bisimCode α β) ≃ BisimType α β`. -/
def bisimCodeEquiv : ∀ α β : IterativeSet U, El (bisimCode α β) ≃ BisimType α β
  | ⟨a, f⟩, ⟨b, g⟩ =>
    (prodCodeEquiv _ _).trans <| Equiv.prodCongr
      ((piEquiv a _).trans <| Equiv.piCongrRight fun x ↦
        (sigmaEquiv b _).trans <| Equiv.sigmaCongrRight fun y ↦ bisimCodeEquiv (f x) (g y))
      ((piEquiv b _).trans <| Equiv.piCongrRight fun y ↦
        (sigmaEquiv a _).trans <| Equiv.sigmaCongrRight fun x ↦ bisimCodeEquiv (f x) (g y))

/-- Small `TarskiUniverse` code for constructive membership `MemType α β`. -/
@[expose] def memCode (α β : IterativeSet U) : U :=
  sigmaCode β.head (fun y ↦ bisimCode α (β.child y))

/-- Decoding equivalence `El (memCode α β) ≃ MemType α β`. -/
def memCodeEquiv (α β : IterativeSet U) : El (memCode α β) ≃ MemType α β :=
  (sigmaEquiv β.head _).trans (Equiv.sigmaCongrRight fun y ↦ bisimCodeEquiv α (β.child y))

/-- Small-code subset separation `{x ∈ α | El (c x)}` on `IterativeSet U`. -/
@[expose] def sepByCode (α : IterativeSet U) (c : El α.head → U) : IterativeSet U :=
  WType.mk (sigmaCode α.head c) (fun p ↦ α.child (sigmaEquiv α.head c p).1)

/-- Membership characterization for `sepByCode α c`. -/
def memType_sepByCode_iff (α : IterativeSet U) (c : El α.head → U) (γ : IterativeSet U) :
    TypeIff (MemType γ (sepByCode α c))
      (Σ i : El α.head, El (c i) × BisimType γ (α.child i)) := by
  refine ⟨fun ⟨p, hp⟩ ↦ let iw := sigmaEquiv α.head c p; ⟨iw.1, iw.2, hp⟩, fun ⟨i, wi, hγ⟩ ↦ ?_⟩
  refine ⟨(sigmaEquiv α.head c).symm ⟨i, wi⟩, hγ.trans (bisimType_of_eq ?_)⟩
  dsimp only [sepByCode, WType.child_mk]; rw [Equiv.apply_symm_apply]

/-- Small `TarskiUniverse` code for the interpretation of a restricted `CZFFormula`. -/
def czfRestrictedCode :
    ∀ {n : ℕ} (φ : CZFFormula n), φ.IsRestricted → (Fin n → IterativeSet U) → U
  | _, .eq i j, _, ρ => bisimCode (ρ i) (ρ j)
  | _, .mem i j, _, ρ => memCode (ρ i) (ρ j)
  | _, .bot, _, _ => finCode 0
  | _, .conj φ ψ, h, ρ => prodCode (czfRestrictedCode φ h.1 ρ) (czfRestrictedCode ψ h.2 ρ)
  | _, .disj φ ψ, h, ρ => sumCode (czfRestrictedCode φ h.1 ρ) (czfRestrictedCode ψ h.2 ρ)
  | _, .imp φ ψ, h, ρ => piCode (czfRestrictedCode φ h.1 ρ) (fun _ ↦ czfRestrictedCode ψ h.2 ρ)
  | _, .ball i φ, h, ρ =>
    piCode (ρ i).head (fun x ↦ czfRestrictedCode φ h (Fin.cases ((ρ i).child x) ρ))
  | _, .bex i φ, h, ρ =>
    sigmaCode (ρ i).head (fun x ↦ czfRestrictedCode φ h (Fin.cases ((ρ i).child x) ρ))
  | _, .all _, h, _ | _, .ex _, h, _ => False.elim h

/-- Decoding equivalence `ULift.{v} (El (czfRestrictedCode φ hφ ρ)) ≃ czfInterp φ ρ`. -/
def czfRestrictedCodeEquiv :
    ∀ {n : ℕ} (φ : CZFFormula n) (hφ : φ.IsRestricted) (ρ : Fin n → IterativeSet U),
      ULift.{v} (El (czfRestrictedCode φ hφ ρ)) ≃ czfInterp φ ρ
  | _, .eq i j, _, ρ => Equiv.ulift.trans ((bisimCodeEquiv (ρ i) (ρ j)).trans Equiv.ulift.symm)
  | _, .mem i j, _, ρ => Equiv.ulift.trans ((memCodeEquiv (ρ i) (ρ j)).trans Equiv.ulift.symm)
  | _, .bot, _, _ => Equiv.refl _
  | _, .conj φ ψ, h, ρ => Equiv.ulift.trans <| (prodCodeEquiv _ _).trans <|
      Equiv.prodCongr (Equiv.ulift.symm.trans (czfRestrictedCodeEquiv φ h.1 ρ))
        (Equiv.ulift.symm.trans (czfRestrictedCodeEquiv ψ h.2 ρ))
  | _, .disj φ ψ, h, ρ => Equiv.ulift.trans <| (sumEquiv _ _).trans <|
      Equiv.sumCongr (Equiv.ulift.symm.trans (czfRestrictedCodeEquiv φ h.1 ρ))
        (Equiv.ulift.symm.trans (czfRestrictedCodeEquiv ψ h.2 ρ))
  | _, .imp φ ψ, h, ρ => Equiv.ulift.trans <| (piEquiv _ _).trans <|
      Equiv.arrowCongr (Equiv.ulift.symm.trans (czfRestrictedCodeEquiv φ h.1 ρ))
        (Equiv.ulift.symm.trans (czfRestrictedCodeEquiv ψ h.2 ρ))
  | _, .ball i φ, h, ρ => Equiv.ulift.trans <| (piEquiv (ρ i).head _).trans <|
      Equiv.piCongrRight fun x ↦
        Equiv.ulift.symm.trans (czfRestrictedCodeEquiv φ h (Fin.cases ((ρ i).child x) ρ))
  | _, .bex i φ, h, ρ => Equiv.ulift.trans <| (sigmaEquiv (ρ i).head _).trans <|
      Equiv.sigmaCongrRight fun x ↦
        Equiv.ulift.symm.trans (czfRestrictedCodeEquiv φ h (Fin.cases ((ρ i).child x) ρ))
  | _, .all _, h, _ | _, .ex _, h, _ => False.elim h

/-- Constructive interpretation of the `CZF` Pairing axiom on `IterativeSet U`. -/
def czfPairingV (a b : IterativeSet U) :
    Σ c : IterativeSet U, ∀ x, TypeIff (MemType x c) (BisimType x a ⊕ BisimType x b) := by
  exact ⟨upairV a b, fun x ↦ memType_upairV_iff x a b⟩

/-- Constructive interpretation of the `CZF` Union axiom on `IterativeSet U`. -/
def czfUnionV (a : IterativeSet U) :
    Σ b : IterativeSet U, ∀ x, TypeIff (MemType x b) (BEx a fun y ↦ MemType x y) := by
  exact ⟨sUnionV a, fun x ↦ memType_sUnionV_iff a x⟩

/-- Constructive interpretation of the `CZF` Infinity axiom on `IterativeSet U`. -/
def czfInfinityV :
    Σ a : IterativeSet U,
      (Σ x, MemType x a) × BAll a (fun x ↦ BEx a fun y ↦ MemType x y) := by
  refine ⟨omegaV, ⟨natToV 0, memType_natToV_omegaV 0⟩, fun i ↦ ?_⟩
  let x := (omegaV (U := U)).child i
  rcases memType_succ_omegaV (memType_child omegaV i) with ⟨j, hj⟩
  exact ⟨j, memType_of_bisimType_right hj x
    (memType_bUnionV_right x (singletonV x) (memType_singletonV_self x))⟩

/-- Constructive interpretation of the `CZF` Extensionality axiom on `IterativeSet U`. -/
def czfExtensionalityV (a b : IterativeSet U)
    (h : ∀ x : IterativeSet U, TypeIff (MemType x a) (MemType x b)) : BisimType a b := by
  exact bisimType_of_ext (fun x hx ↦ (h x).1 hx) (fun x hx ↦ (h x).2 hx)

/-- Constructive interpretation of the `CZF` Set Induction schema on `IterativeSet U`. -/
def czfSetInductionV {n : ℕ} (φ : CZFFormula (n + 1)) (ρ : Fin n → IterativeSet U)
    (step : ∀ a, BAll a (fun x ↦ czfInterp φ (Fin.cases x ρ)) → czfInterp φ (Fin.cases a ρ)) :
    ∀ a : IterativeSet U, czfInterp φ (Fin.cases a ρ) := by
  exact tiIterativeSet step

/-- Constructive interpretation of the `CZF` Restricted Separation schema on `IterativeSet U`. -/
def czfRestrictedSepV {n : ℕ} (φ : CZFFormula (n + 1)) (hφ : φ.IsRestricted)
    (ρ : Fin n → IterativeSet U) (a : IterativeSet U) :
    Σ b : IterativeSet U, ∀ x,
      TypeIff (MemType x b) (MemType x a × czfInterp φ (Fin.cases x ρ)) := by
  let c : El a.head → U := fun i ↦ czfRestrictedCode φ hφ (Fin.cases (a.child i) ρ)
  refine ⟨sepByCode a c, fun x ↦ ⟨fun hm ↦ ?_, fun ⟨⟨i, hxi⟩, hφx⟩ ↦ ?_⟩⟩
  · rcases (memType_sepByCode_iff a c x).1 hm with ⟨i, wi, hxi⟩
    exact ⟨⟨i, hxi⟩, czfInterp_congr φ (finCasesBisim hxi.symm fun k ↦ BisimType.refl (ρ k))
      (czfRestrictedCodeEquiv φ hφ (Fin.cases (a.child i) ρ) ⟨wi⟩)⟩
  · let hφi := czfInterp_congr φ (finCasesBisim hxi fun k ↦ BisimType.refl (ρ k)) hφx
    exact (memType_sepByCode_iff a c x).2
      ⟨i, ((czfRestrictedCodeEquiv φ hφ (Fin.cases (a.child i) ρ)).symm hφi).down, hxi⟩

/-- Constructive interpretation of the `CZF` Subset Collection schema on `IterativeSet U`. -/
def czfSubsetCollectionV {n : ℕ} (ψ : CZFFormula (n + 3)) (ρ : Fin n → IterativeSet U)
    (a b : IterativeSet U) :
    Σ c : IterativeSet U, ∀ u : IterativeSet U,
      BAll a (fun x ↦ BEx b fun y ↦ czfInterp ψ (Fin.cases y (Fin.cases x (Fin.cases u ρ)))) →
      BEx c (fun z ↦
        BAll a (fun x ↦ BEx z fun y ↦ czfInterp ψ (Fin.cases y (Fin.cases x (Fin.cases u ρ)))) ×
        BAll z (fun y ↦ BEx a fun x ↦
          czfInterp ψ (Fin.cases y (Fin.cases x (Fin.cases u ρ))))) := by
  let pc := piCode a.head (fun _ ↦ b.head)
  let c : IterativeSet U := WType.mk pc (fun p ↦
    WType.mk a.head (fun i ↦ b.child (piEquiv a.head (fun _ ↦ b.head) p i)))
  refine ⟨c, fun u H ↦ ?_⟩
  let p : El pc := (piEquiv a.head (fun _ ↦ b.head)).symm (fun i ↦ (H i).1)
  have hp : ∀ i : El a.head, (c.child p).child i = b.child (H i).1 := fun i ↦ by
    dsimp only [c, WType.child_mk]; rw [Equiv.apply_symm_apply]
  exact ⟨p, fun i ↦ ⟨i, hp i ▸ (H i).2⟩, fun i ↦ ⟨i, hp i ▸ (H i).2⟩⟩

/-- Constructive interpretation of the `CZF` Strong Collection schema on `IterativeSet U`. -/
def czfStrongCollectionV {n : ℕ} (ψ : CZFFormula (n + 2)) (ρ : Fin n → IterativeSet U)
    (a : IterativeSet U)
    (H : BAll a (fun x ↦ Σ y : IterativeSet U, czfInterp ψ (Fin.cases y (Fin.cases x ρ)))) :
    Σ b : IterativeSet U,
      BAll a (fun x ↦ BEx b fun y ↦ czfInterp ψ (Fin.cases y (Fin.cases x ρ))) ×
      BAll b (fun y ↦ BEx a fun x ↦ czfInterp ψ (Fin.cases y (Fin.cases x ρ))) := by
  exact ⟨WType.mk a.head (fun i ↦ (H i).1), fun i ↦ ⟨i, (H i).2⟩, fun i ↦ ⟨i, (H i).2⟩⟩

private theorem finCases_comp_rename {k n : ℕ} (σ : Fin k → Fin n) (β : IterativeSet U)
    (ρ : Fin n → IterativeSet U) :
    Fin.cases β ρ ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases β (ρ ∘ σ) :=
  funext fun m ↦ Fin.cases rfl (fun _ ↦ rfl) m

private theorem czfInterp_rename_eq {m n : ℕ} (σ : Fin m → Fin n) (φ : CZFFormula m)
    (ρ : Fin n → IterativeSet U) : czfInterp (φ.rename σ) ρ = czfInterp φ (ρ ∘ σ) := by
  induction φ generalizing n with
  | eq _ _ | mem _ _ | bot => rfl
  | conj _ _ ih₁ ih₂ => exact congrArg₂ Prod (ih₁ σ ρ) (ih₂ σ ρ)
  | disj _ _ ih₁ ih₂ => exact congrArg₂ Sum (ih₁ σ ρ) (ih₂ σ ρ)
  | imp _ _ ih₁ ih₂ => exact congrArg₂ (fun A B : Type (max u v) ↦ A → B) (ih₁ σ ρ) (ih₂ σ ρ)
  | ball i φ ih =>
    exact congrArg (BAll (ρ (σ i)))
      (funext fun β ↦ (ih _ _).trans (congrArg (czfInterp φ) (finCases_comp_rename σ β ρ)))
  | bex i φ ih =>
    exact congrArg (BEx (ρ (σ i)))
      (funext fun β ↦ (ih _ _).trans (congrArg (czfInterp φ) (finCases_comp_rename σ β ρ)))
  | all φ ih =>
    exact congrArg (fun F : IterativeSet U → _ ↦ ∀ α, F α)
      (funext fun β ↦ (ih _ _).trans (congrArg (czfInterp φ) (finCases_comp_rename σ β ρ)))
  | ex φ ih =>
    exact congrArg Sigma
      (funext fun β ↦ (ih _ _).trans (congrArg (czfInterp φ) (finCases_comp_rename σ β ρ)))

private def czfInterp_rename_cast {m n : ℕ} {σ : Fin m → Fin n} {φ : CZFFormula m}
    {ρ : Fin n → IterativeSet U} {ρ' : Fin m → IterativeSet U} (h : ∀ k, ρ (σ k) = ρ' k) :
    TypeIff (czfInterp (φ.rename σ) ρ) (czfInterp φ ρ') :=
  let eq := (czfInterp_rename_eq σ φ ρ).trans (congrArg (czfInterp φ) (funext h))
  ⟨fun x ↦ eq ▸ x, fun x ↦ eq.symm ▸ x⟩

private def czfAxiomsInterp :
    czfInterp (U := U) czfPairingSentence Fin.elim0 ×
    czfInterp (U := U) czfUnionSentence Fin.elim0 ×
    czfInterp (U := U) czfInfinitySentence Fin.elim0 ×
    czfInterp (U := U) czfExtensionalitySentence Fin.elim0 ×
    (∀ {n} (φ : CZFFormula (n + 1)) (ρ : Fin n → IterativeSet U),
      czfInterp (czfSetInductionFormula φ) ρ) ×
    (∀ {n} (φ : CZFFormula (n + 1)), φ.IsRestricted → ∀ ρ : Fin n → IterativeSet U,
      czfInterp (czfRestrictedSepFormula φ) ρ) ×
    (∀ {n} (ψ : CZFFormula (n + 3)) (ρ : Fin n → IterativeSet U),
      czfInterp (czfSubsetCollectionFormula ψ) ρ) ×
    (∀ {n} (ψ : CZFFormula (n + 2)) (ρ : Fin n → IterativeSet U),
      czfInterp (czfStrongCollectionFormula ψ) ρ) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, ?_, fun a b h ↦ ?_, fun φ ρ step ↦ ?_,
    fun φ hφ ρ a ↦ ?_, fun ψ ρ a b ↦ ?_, fun ψ ρ a H ↦ ?_⟩
  · rcases czfPairingV a b with ⟨c, hc⟩
    exact ⟨c, fun x ↦ ⟨fun hm ↦ ((hc x).1 hm.down).map ULift.up ULift.up,
      fun hs ↦ ⟨(hc x).2 (hs.map ULift.down ULift.down)⟩⟩⟩
  · rcases czfUnionV a with ⟨b, hb⟩
    exact ⟨b, fun x ↦ ⟨fun hm ↦ let ⟨i, hx⟩ := (hb x).1 hm.down; ⟨i, ⟨hx⟩⟩,
      fun ⟨i, hx⟩ ↦ ⟨(hb x).2 ⟨i, hx.down⟩⟩⟩⟩
  · rcases czfInfinityV (U := U) with ⟨w, ⟨x₀, hx₀⟩, hs⟩
    exact ⟨w, ⟨x₀, ⟨hx₀⟩⟩, fun i ↦ let ⟨j, hj⟩ := hs i; ⟨j, ⟨hj⟩⟩⟩
  · exact ⟨czfExtensionalityV a b fun x ↦
      ⟨fun hm ↦ ((h x).1 ⟨hm⟩).down, fun hm ↦ ((h x).2 ⟨hm⟩).down⟩⟩
  · exact czfSetInductionV φ ρ fun a iha ↦ step a fun j ↦
      (czfInterp_rename_cast (by rintro (_ | k) <;> rfl)).2 (iha j)
  · rcases czfRestrictedSepV φ hφ ρ a with ⟨b, hb⟩
    exact ⟨b, fun x ↦ ⟨fun hm ↦ let ⟨hxa, hφx⟩ := (hb x).1 hm.down
      ⟨⟨hxa⟩, (czfInterp_rename_cast (by rintro (_ | k) <;> rfl)).2 hφx⟩,
      fun ⟨hxa, hφx⟩ ↦ ⟨(hb x).2 ⟨hxa.down,
        (czfInterp_rename_cast (by rintro (_ | k) <;> rfl)).1 hφx⟩⟩⟩⟩
  · rcases czfSubsetCollectionV ψ ρ a b with ⟨c, hc⟩; refine ⟨c, fun u H ↦ ?_⟩
    rcases hc u (fun i ↦ let ⟨j, hj⟩ := H i
        ⟨j, (czfInterp_rename_cast (by rintro (_ | _ | _ | k) <;> rfl)).1 hj⟩) with
      ⟨k, hfwd, hbwd⟩
    exact ⟨k, fun i ↦ let ⟨j, hj⟩ := hfwd i
        ⟨j, (czfInterp_rename_cast (by rintro (_ | _ | _ | m) <;> rfl)).2 hj⟩,
      fun j ↦ let ⟨i, hi⟩ := hbwd j
        ⟨i, (czfInterp_rename_cast (by rintro (_ | _ | _ | m) <;> rfl)).2 hi⟩⟩
  · rcases czfStrongCollectionV ψ ρ a (fun i ↦ let ⟨y, hy⟩ := H i
        ⟨y, (czfInterp_rename_cast (by rintro (_ | _ | k) <;> rfl)).1 hy⟩) with ⟨b, hfwd, hbwd⟩
    exact ⟨b, fun i ↦ let ⟨j, hj⟩ := hfwd i
        ⟨j, (czfInterp_rename_cast (by rintro (_ | _ | k) <;> rfl)).2 hj⟩,
      fun j ↦ let ⟨i, hi⟩ := hbwd j
        ⟨i, (czfInterp_rename_cast (by rintro (_ | _ | k) <;> rfl)).2 hi⟩⟩

/-! ### 2. Relativized `CZF` Satisfaction `IsCZFModelV` and Subuniverse Model Transfer -/

/-- Relativized interpretation of `CZFFormula n` inside `⟨a, ∈ ↾ (a × a)⟩`. -/
@[expose] def czfInterpIn (a : IterativeSet U) :
    {n : ℕ} → CZFFormula n → (Fin n → El a.head) → Type u
  | _, .eq i j, ρ => BisimType (a.child (ρ i)) (a.child (ρ j))
  | _, .mem i j, ρ => MemType (a.child (ρ i)) (a.child (ρ j))
  | _, .bot, _ => El (finCode (U := U) 0)
  | _, .conj φ ψ, ρ => czfInterpIn a φ ρ × czfInterpIn a ψ ρ
  | _, .disj φ ψ, ρ => czfInterpIn a φ ρ ⊕ czfInterpIn a ψ ρ
  | _, .imp φ ψ, ρ => czfInterpIn a φ ρ → czfInterpIn a ψ ρ
  | _, .ball i φ, ρ =>
    ∀ x : El a.head, MemType (a.child x) (a.child (ρ i)) → czfInterpIn a φ (Fin.cases x ρ)
  | _, .bex i φ, ρ =>
    Σ x : El a.head, MemType (a.child x) (a.child (ρ i)) × czfInterpIn a φ (Fin.cases x ρ)
  | _, .all φ, ρ => ∀ x : El a.head, czfInterpIn a φ (Fin.cases x ρ)
  | _, .ex φ, ρ => Σ x : El a.head, czfInterpIn a φ (Fin.cases x ρ)

private def finCasesChildBisim {n : ℕ} {a b : IterativeSet U} {x₁ : El a.head} {x₂ : El b.head}
    {ρ₁ : Fin n → El a.head} {ρ₂ : Fin n → El b.head} (h₀ : BisimType (a.child x₁) (b.child x₂))
    (hρ : ∀ i : Fin n, BisimType (a.child (ρ₁ i)) (b.child (ρ₂ i))) :
    ∀ m : Fin (n + 1), BisimType (a.child (Fin.cases x₁ ρ₁ m)) (b.child (Fin.cases x₂ ρ₂ m)) :=
  Fin.cases h₀ hρ

/-- Bisimulation transport for relativized formula interpretation `czfInterpIn`. -/
def czfInterpIn_congr {a b : IterativeSet U} (hab : BisimType a b) :
    ∀ {n : ℕ} (φ : CZFFormula n) {ρ₁ : Fin n → El a.head} {ρ₂ : Fin n → El b.head},
      (∀ i : Fin n, BisimType (a.child (ρ₁ i)) (b.child (ρ₂ i))) →
      czfInterpIn a φ ρ₁ → czfInterpIn b φ ρ₂
  | _, .eq i j, _, _, hρ => fun hij ↦ (hρ i).symm.trans (hij.trans (hρ j))
  | _, .mem i j, _, _, hρ => memType_congr_both (hρ i) (hρ j)
  | _, .bot, _, _, _ => id
  | _, .conj φ ψ, _, _, hρ =>
    fun hp ↦ ⟨czfInterpIn_congr hab φ hρ hp.1, czfInterpIn_congr hab ψ hρ hp.2⟩
  | _, .disj φ ψ, _, _, hρ => Sum.elim (fun hp ↦ .inl (czfInterpIn_congr hab φ hρ hp))
      (fun hq ↦ .inr (czfInterpIn_congr hab ψ hρ hq))
  | _, .imp φ ψ, _, _, hρ => fun hf hφ₂ ↦
    czfInterpIn_congr hab ψ hρ (hf (czfInterpIn_congr hab.symm φ (fun i ↦ (hρ i).symm) hφ₂))
  | _, .ball i φ, _, _, hρ => fun hb y hy ↦ let ⟨x, hxy⟩ := hab.bwd y
    czfInterpIn_congr hab φ (finCasesChildBisim hxy hρ)
      (hb x (memType_congr_both hxy.symm (hρ i).symm hy))
  | _, .bex i φ, _, _, hρ => fun ⟨x, hx, hφ⟩ ↦ let ⟨y, hxy⟩ := hab.fwd x
    ⟨y, memType_congr_both hxy (hρ i) hx, czfInterpIn_congr hab φ (finCasesChildBisim hxy hρ) hφ⟩
  | _, .all φ, _, _, hρ => fun ha y ↦ let ⟨x, hxy⟩ := hab.bwd y
    czfInterpIn_congr hab φ (finCasesChildBisim hxy hρ) (ha x)
  | _, .ex φ, _, _, hρ => fun ⟨x, hφ⟩ ↦ let ⟨y, hxy⟩ := hab.fwd x
    ⟨y, czfInterpIn_congr hab φ (finCasesChildBisim hxy hρ) hφ⟩

/-- Constructive satisfaction of all eight axioms of `CZF` in `⟨a, ∈ ↾ (a × a)⟩`. -/
@[expose] def IsCZFModelV (a : IterativeSet U) : Type u :=
  czfInterpIn a czfPairingSentence Fin.elim0 ×
    czfInterpIn a czfUnionSentence Fin.elim0 ×
    czfInterpIn a czfInfinitySentence Fin.elim0 ×
    czfInterpIn a czfExtensionalitySentence Fin.elim0 ×
    (∀ {n : ℕ} (φ : CZFFormula (n + 1)) (ρ : Fin n → El a.head),
      czfInterpIn a (czfSetInductionFormula φ) ρ) ×
    (∀ {n : ℕ} (φ : CZFFormula (n + 1)), φ.IsRestricted → ∀ ρ : Fin n → El a.head,
      czfInterpIn a (czfRestrictedSepFormula φ) ρ) ×
    (∀ {n : ℕ} (ψ : CZFFormula (n + 3)) (ρ : Fin n → El a.head),
      czfInterpIn a (czfSubsetCollectionFormula ψ) ρ) ×
    (∀ {n : ℕ} (ψ : CZFFormula (n + 2)) (ρ : Fin n → El a.head),
      czfInterpIn a (czfStrongCollectionFormula ψ) ρ)

/-- Constructive bisimulation invariance of `IsCZFModelV`. -/
def IsCZFModelV.congr {a b : IterativeSet U} (hab : BisimType a b) (ha : IsCZFModelV a) :
    IsCZFModelV b := by
  let h0 : ∀ i : Fin 0, BisimType (a.child (Fin.elim0 i)) (b.child (Fin.elim0 i)) :=
    fun i ↦ Fin.elim0 i
  exact ⟨czfInterpIn_congr hab czfPairingSentence h0 ha.1,
    czfInterpIn_congr hab czfUnionSentence h0 ha.2.1,
    czfInterpIn_congr hab czfInfinitySentence h0 ha.2.2.1,
    czfInterpIn_congr hab czfExtensionalitySentence h0 ha.2.2.2.1,
    fun φ ρ₂ ↦ czfInterpIn_congr hab (czfSetInductionFormula φ)
      (fun i ↦ (hab.bwd (ρ₂ i)).2) (ha.2.2.2.2.1 φ fun i ↦ (hab.bwd (ρ₂ i)).1),
    fun φ hφ ρ₂ ↦ czfInterpIn_congr hab (czfRestrictedSepFormula φ)
      (fun i ↦ (hab.bwd (ρ₂ i)).2) (ha.2.2.2.2.2.1 φ hφ fun i ↦ (hab.bwd (ρ₂ i)).1),
    fun ψ ρ₂ ↦ czfInterpIn_congr hab (czfSubsetCollectionFormula ψ)
      (fun i ↦ (hab.bwd (ρ₂ i)).2) (ha.2.2.2.2.2.2.1 ψ fun i ↦ (hab.bwd (ρ₂ i)).1),
    fun ψ ρ₂ ↦ czfInterpIn_congr hab (czfStrongCollectionFormula ψ)
      (fun i ↦ (hab.bwd (ρ₂ i)).2) (ha.2.2.2.2.2.2.2 ψ fun i ↦ (hab.bwd (ρ₂ i)).1)⟩

section SubuniverseTransfer
variable {U₀ : Type u} [TarskiUniverse.{u, u} U₀]

/-- Generic iterative-set embedding `IterativeSet U₀ → IterativeSet U`. -/
@[expose] def embedIterSet (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    IterativeSet U₀ → IterativeSet U
  | ⟨b, g⟩ => ⟨decode₀ b, fun i ↦ embedIterSet decode₀ elEquiv₀ (g (elEquiv₀ b i))⟩

@[simp] theorem embedIterSet_mk (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (b : U₀) (g : TarskiUniverse.El (U := U₀) b → IterativeSet U₀) :
    embedIterSet decode₀ elEquiv₀ (WType.mk b g) =
      WType.mk (decode₀ b) (fun i ↦ embedIterSet decode₀ elEquiv₀ (g (elEquiv₀ b i))) := by rfl

/-- Canonical equivalence between the branching domain of `uniIterSet` and `IterativeSet U₀`. -/
@[expose] def uniIterSetEquiv (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    El (wCode u₀Code (fun x ↦ decode₀ (u₀Equiv x))) ≃ IterativeSet U₀ :=
  (wEquiv u₀Code (fun x ↦ decode₀ (u₀Equiv x))).trans
    (WType.mapEquiv u₀Equiv (fun x ↦ elEquiv₀ (u₀Equiv x)))

@[simp] theorem uniIterSetEquiv_apply (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (w : El (wCode u₀Code (fun x ↦ decode₀ (u₀Equiv x)))) :
    uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀ w =
      WType.mapEquiv u₀Equiv (fun x ↦ elEquiv₀ (u₀Equiv x))
        (wEquiv u₀Code (fun x ↦ decode₀ (u₀Equiv x)) w) := by rfl

/-- Universe iterative set in `IterativeSet U` collecting all embedded sets of `U₀`. -/
@[expose] def uniIterSet (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) : IterativeSet U :=
  WType.mk (wCode u₀Code (fun x ↦ decode₀ (u₀Equiv x)))
    (fun w ↦ embedIterSet decode₀ elEquiv₀ (uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀ w))

theorem uniIterSet_def (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀ =
      WType.mk (wCode u₀Code (fun x ↦ decode₀ (u₀Equiv x)))
        (fun w ↦ embedIterSet decode₀ elEquiv₀
          (uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀ w)) := by rfl

@[simp] theorem uniIterSet_head (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀).head =
      wCode u₀Code (fun x ↦ decode₀ (u₀Equiv x)) := by rfl

@[simp] theorem uniIterSet_child (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (w : El (wCode u₀Code (fun x ↦ decode₀ (u₀Equiv x)))) :
    (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀).child w =
      embedIterSet decode₀ elEquiv₀ (uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀ w) := by rfl

/-- Every universe iterative set `uniIterSet` is transitive (`IsTransitiveV`). -/
def isTransitiveV_uniIterSet (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    IsTransitiveV (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀) := by
  intro w; let eW := uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀
  change BAll (embedIterSet decode₀ elEquiv₀ (eW w))
    (fun γ ↦ MemType γ (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀))
  rcases eW w with ⟨b, g⟩; intro i; refine ⟨eW.symm (g (elEquiv₀ b i)), bisimType_of_eq ?_⟩
  dsimp only [uniIterSet, WType.child_mk, embedIterSet]; rw [Equiv.apply_symm_apply]; rfl

private def embBisimIff (d : U₀ → U) (e : ∀ b : U₀, El (d b) ≃ TarskiUniverse.El (U := U₀) b) :
    ∀ x y : IterativeSet U₀,
      TypeIff (BisimType x y) (BisimType (embedIterSet d e x) (embedIterSet d e y))
  | ⟨a, f⟩, ⟨b, g⟩ =>
    ⟨fun ⟨h₁, h₂⟩ ↦
      ⟨fun i ↦ let ⟨y₀, hxy₀⟩ := h₁ (e a i)
        ⟨(e b).symm y₀, ((embBisimIff d e _ _).1 hxy₀).trans
          (bisimType_of_eq (congrArg (fun z ↦ embedIterSet d e (g z))
            ((e b).apply_symm_apply y₀).symm))⟩,
       fun j ↦ let ⟨x₀, hxy₀⟩ := h₂ (e b j)
        ⟨(e a).symm x₀, (bisimType_of_eq (congrArg (fun z ↦ embedIterSet d e (f z))
          ((e a).apply_symm_apply x₀))).trans ((embBisimIff d e _ _).1 hxy₀)⟩⟩,
     fun ⟨h₁, h₂⟩ ↦
      ⟨fun x₀ ↦ let ⟨j, hij⟩ := h₁ ((e a).symm x₀)
        ⟨e b j, (bisimType_of_eq (congrArg f ((e a).apply_symm_apply x₀).symm)).trans
          ((embBisimIff d e _ _).2 hij)⟩,
       fun y₀ ↦ let ⟨i, hij⟩ := h₂ ((e b).symm y₀)
        ⟨e a i, ((embBisimIff d e _ _).2 hij).trans
          (bisimType_of_eq (congrArg g ((e b).apply_symm_apply y₀)))⟩⟩⟩

/-- Bidirectional preservation and reflection of `BisimType` under `embedIterSet`. -/
def embedIterSet_bisimType_iff (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (x y : IterativeSet U₀) :
    TypeIff (BisimType x y)
      (BisimType (embedIterSet decode₀ elEquiv₀ x) (embedIterSet decode₀ elEquiv₀ y)) := by
  exact embBisimIff decode₀ elEquiv₀ x y

/-- Bidirectional preservation and reflection of `MemType` under `embedIterSet`. -/
def embedIterSet_memType_iff (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b)
    (x y : IterativeSet U₀) :
    TypeIff (MemType x y)
      (MemType (embedIterSet decode₀ elEquiv₀ x) (embedIterSet decode₀ elEquiv₀ y)) := by
  rcases y with ⟨b, g⟩
  exact ⟨fun ⟨j₀, hxj⟩ ↦ ⟨(elEquiv₀ b).symm j₀,
      ((embBisimIff decode₀ elEquiv₀ x (g j₀)).1 hxj).trans
        (bisimType_of_eq (congrArg (fun z ↦ embedIterSet decode₀ elEquiv₀ (g z))
          ((elEquiv₀ b).apply_symm_apply j₀).symm))⟩,
    fun ⟨j, hxj⟩ ↦ ⟨elEquiv₀ b j, (embBisimIff decode₀ elEquiv₀ x (g (elEquiv₀ b j))).2 hxj⟩⟩

private def stepUniIff {α : Type*} {n : ℕ} (ξf : α ≃ IterativeSet U₀)
    {φ : CZFFormula (n + 1)} {P : Type u} {x : α} {β : IterativeSet U₀} {ρ : Fin n → α}
    (ih : TypeIff P (czfInterp (U := U₀) φ (fun m ↦ ξf (Fin.cases x ρ m))))
    (hβ : BisimType (ξf x) β) :
    TypeIff P (czfInterp (U := U₀) φ (Fin.cases β (fun i ↦ ξf (ρ i)))) := by
  have h₁ : ∀ m : Fin (n + 1),
      BisimType (ξf (Fin.cases x ρ m)) (Fin.cases β (fun i ↦ ξf (ρ i)) m) :=
    Fin.cases hβ (fun i ↦ BisimType.refl (ξf (ρ i)))
  have h₂ : ∀ m : Fin (n + 1),
      BisimType (Fin.cases β (fun i ↦ ξf (ρ i)) m) (ξf (Fin.cases x ρ m)) :=
    Fin.cases hβ.symm (fun i ↦ BisimType.refl (ξf (ρ i)))
  exact ⟨fun p ↦ czfInterp_congr φ h₁ (ih.1 p), fun q ↦ ih.2 (czfInterp_congr φ h₂ q)⟩

private def uniInterpIff (c : U) (ec : El c ≃ U₀) (d : U₀ → U)
    (ed : ∀ b : U₀, El (d b) ≃ TarskiUniverse.El (U := U₀) b) :
    ∀ {n : ℕ} (φ : CZFFormula n) (ρ : Fin n → El (uniIterSet c ec d ed).head),
      TypeIff (czfInterpIn (uniIterSet c ec d ed) φ ρ)
        (czfInterp (U := U₀) φ (fun i ↦ uniIterSetEquiv c ec d ed (ρ i)))
  | _, .eq _ _, _ => let e := embBisimIff d ed _ _; ⟨fun h ↦ ⟨e.2 h⟩, fun h ↦ e.1 h.down⟩
  | _, .mem _ _, _ =>
    let e := embedIterSet_memType_iff d ed _ _; ⟨fun h ↦ ⟨e.2 h⟩, fun h ↦ e.1 h.down⟩
  | _, .bot, _ => ⟨fun x ↦ Fin.elim0 (finEquiv 0 x),
      fun x ↦ Fin.elim0 (TarskiUniverse.finEquiv (U := U₀) 0 x.down)⟩
  | _, .conj φ ψ, ρ =>
    let eφ := uniInterpIff c ec d ed φ ρ; let eψ := uniInterpIff c ec d ed ψ ρ
    ⟨fun hp ↦ ⟨eφ.1 hp.1, eψ.1 hp.2⟩, fun hp ↦ ⟨eφ.2 hp.1, eψ.2 hp.2⟩⟩
  | _, .disj φ ψ, ρ =>
    let eφ := uniInterpIff c ec d ed φ ρ; let eψ := uniInterpIff c ec d ed ψ ρ
    ⟨fun hs ↦ hs.map eφ.1 eψ.1, fun hs ↦ hs.map eφ.2 eψ.2⟩
  | _, .imp φ ψ, ρ =>
    let eφ := uniInterpIff c ec d ed φ ρ; let eψ := uniInterpIff c ec d ed ψ ρ
    ⟨fun hf h₀ ↦ eψ.1 (hf (eφ.2 h₀)), fun hf h₁ ↦ eψ.2 (hf (eφ.1 h₁))⟩
  | _, .ball i φ, ρ =>
    let ξf := uniIterSetEquiv c ec d ed
    ⟨fun hb k ↦ let ξ := (ξf (ρ i)).child k; let x := ξf.symm ξ
        let hβ : BisimType (ξf x) ξ := bisimType_of_eq (ξf.apply_symm_apply ξ)
        (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ)) hβ).1
          (hb x ((embedIterSet_memType_iff d ed (ξf x) (ξf (ρ i))).1 ⟨k, hβ⟩)),
     fun hb x hx ↦ let ⟨k, hxk⟩ := (embedIterSet_memType_iff d ed (ξf x) (ξf (ρ i))).2 hx
        (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ)) hxk).2 (hb k)⟩
  | _, .bex i φ, ρ =>
    let ξf := uniIterSetEquiv c ec d ed
    ⟨fun ⟨x, hx, hφ⟩ ↦ let ⟨k, hxk⟩ := (embedIterSet_memType_iff d ed (ξf x) (ξf (ρ i))).2 hx
        ⟨k, (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ)) hxk).1 hφ⟩,
     fun ⟨k, hφ₀⟩ ↦ let ξ := (ξf (ρ i)).child k; let x := ξf.symm ξ
        let hβ : BisimType (ξf x) ξ := bisimType_of_eq (ξf.apply_symm_apply ξ)
        ⟨x, (embedIterSet_memType_iff d ed (ξf x) (ξf (ρ i))).1 ⟨k, hβ⟩,
          (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ)) hβ).2 hφ₀⟩⟩
  | _, .all φ, ρ =>
    let ξf := uniIterSetEquiv c ec d ed
    ⟨fun ha α₀ ↦ let x := ξf.symm α₀
        (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ))
          (bisimType_of_eq (ξf.apply_symm_apply α₀))).1 (ha x),
     fun ha x ↦ (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ))
        (BisimType.refl _)).2 (ha (ξf x))⟩
  | _, .ex φ, ρ =>
    let ξf := uniIterSetEquiv c ec d ed
    ⟨fun ⟨x, hφ⟩ ↦ ⟨ξf x, (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ))
        (BisimType.refl _)).1 hφ⟩,
     fun ⟨α₀, hφ₀⟩ ↦ let x := ξf.symm α₀
        ⟨x, (stepUniIff ξf (uniInterpIff c ec d ed φ (Fin.cases x ρ))
          (bisimType_of_eq (ξf.apply_symm_apply α₀))).2 hφ₀⟩⟩

/-- Every reflected universe set `uniIterSet` constructively models `CZF` (`IsCZFModelV`). -/
def isCZFModelV_uniIterSet (u₀Code : U) (u₀Equiv : El u₀Code ≃ U₀) (decode₀ : U₀ → U)
    (elEquiv₀ : ∀ b : U₀, El (decode₀ b) ≃ TarskiUniverse.El (U := U₀) b) :
    IsCZFModelV (uniIterSet u₀Code u₀Equiv decode₀ elEquiv₀) := by
  let ax₀ := czfAxiomsInterp (U := U₀)
  let tr {n : ℕ} (φ : CZFFormula n) (ρ : Fin n → _) :=
    (uniInterpIff u₀Code u₀Equiv decode₀ elEquiv₀ φ ρ).2
  have h0 : (fun i : Fin 0 ↦ uniIterSetEquiv u₀Code u₀Equiv decode₀ elEquiv₀ (Fin.elim0 i)) =
      Fin.elim0 := by funext i; exact Fin.elim0 i
  exact ⟨tr _ Fin.elim0 (h0 ▸ ax₀.1), tr _ Fin.elim0 (h0 ▸ ax₀.2.1),
    tr _ Fin.elim0 (h0 ▸ ax₀.2.2.1), tr _ Fin.elim0 (h0 ▸ ax₀.2.2.2.1),
    fun φ ρ ↦ tr _ ρ (ax₀.2.2.2.2.1 φ _), fun φ hφ ρ ↦ tr _ ρ (ax₀.2.2.2.2.2.1 φ hφ _),
    fun ψ ρ ↦ tr _ ρ (ax₀.2.2.2.2.2.2.1 ψ _), fun ψ ρ ↦ tr _ ρ (ax₀.2.2.2.2.2.2.2 ψ _)⟩

end SubuniverseTransfer


end ConstructiveCZF

end Papers.arxiv_2402_15074
