module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.Calculus

/-!
# Height-Preserving Invertibility and Cut Admissibility

Formalizes the structural proof-theoretic properties of `G3DS_n^k` from Section 3 (`calculi.tex`,
`thm:gtdsnk-properties` items 3–4): height-preserving invertibility of all rules and syntactic
admissibility of `Cut` (used in `AdmissibleRules.lean` for `fig:admiss-rules-for-proof-search`).

## Main declarations
- `Papers.arxiv_2402_03148.HpDerives`: Height-bounded derivations in `G3DS_n^k`.
- `Papers.arxiv_2402_03148.derives_conR_erase`, `derives_disR_erase`, `derives_boxR_erase`,
  `derives_agBoxR_erase`, `derives_oughtR_erase`: Erasing admissible logical rules.
- `Papers.arxiv_2402_03148.derives_conR_inv_left_hp`, `derives_conR_inv_right_hp`,
  `derives_disR_inv_hp`, `derives_boxR_inv_hp`, `derives_agBoxR_inv_hp`,
  `derives_oughtR_inv_hp`: Strong height-preserving invertibility (`thm:gtdsnk-properties` item 3).
- `Papers.arxiv_2402_03148.cut_admissible`, `provable_cut`: Admissibility of cut
  (`thm:gtdsnk-properties` item 4).

## Source correspondence
- `calculi.tex` (`thm:gtdsnk-properties` items 3–4, lines 304–306).
-/

namespace Papers.arxiv_2402_03148

public section

/-- A height-bounded derivation in `G3DS_n^k`, witnessing a derivation of `Λ` of height
at most `bound`. -/
structure HpDerives (n k : ℕ) (Λ : Sequent n) (bound : ℕ) : Type where
  /-- Actual height of the derivation tree. -/
  height : ℕ
  /-- Upper bound on the derivation height. -/
  le : height ≤ bound
  /-- Underlying height-indexed derivation tree. -/
  der : Derives n k Λ height

namespace HpDerives

/-- Package a height-indexed derivation as a height-bounded derivation. -/
def ofDerives {n k : ℕ} {Λ : Sequent n} {h : ℕ} (d : Derives n k Λ h) : HpDerives n k Λ h :=
  ⟨h, le_rfl, d⟩

/-- Relax the height upper bound monotonically. -/
def mono {n k : ℕ} {Λ : Sequent n} {b₁ b₂ : ℕ} (d : HpDerives n k Λ b₁) (hle : b₁ ≤ b₂) :
    HpDerives n k Λ b₂ :=
  ⟨d.height, d.le.trans hle, d.der⟩

/-- Height-preserving weakening on height-bounded derivations. -/
def wk {n k : ℕ} {Λ Λ' : Sequent n} {b : ℕ} (d : HpDerives n k Λ b) (hsub : Λ ⊆ Λ') :
    HpDerives n k Λ' b :=
  ⟨d.height, d.le, derives_wk_hp d.der hsub⟩

/-- Height-preserving label substitution on height-bounded derivations. -/
def sub {n k : ℕ} {Λ : Sequent n} {b : ℕ} (a c : ℕ) (d : HpDerives n k Λ b) :
    HpDerives n k (Λ.subst a c) b :=
  ⟨d.height, d.le, derives_sub_hp a c d.der⟩

end HpDerives

/-! ### Erasing admissible logical rules -/

/-- Erasing conjunction rule `conR`. -/
def derives_conR_erase {n k : ℕ} {Λ : Sequent n} {h₁ h₂ : ℕ} (w : ℕ) (φ ψ : Formula n)
    (d₁ : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩ h₁)
    (d₂ : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, ψ) Λ.gamma⟩ h₂) :
    Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .and φ ψ) Λ.gamma⟩ (max h₁ h₂ + 1) :=
  .conR w φ ψ (Finset.mem_insert_self _ _)
    (derives_wk_hp d₁ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
    (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))

/-- Erasing disjunction rule `disR`. -/
def derives_disR_erase {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w : ℕ) (φ ψ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) (insert (w, ψ) Λ.gamma)⟩ h) :
    Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .or φ ψ) Λ.gamma⟩ (h + 1) :=
  .disR w φ ψ (Finset.mem_insert_self _ _)
    (derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))))

/-- Erasing settledness necessity rule `boxR`. -/
def derives_boxR_erase {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w u : ℕ) (φ : Formula n)
    (hu : u ∉ (⟨Λ.rel, Λ.ideal, insert (w, .box φ) Λ.gamma⟩ : Sequent n).labels)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
    Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .box φ) Λ.gamma⟩ (h + 1) :=
  .boxR w u φ (Finset.mem_insert_self _ _) hu
    (derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))

/-- Erasing agentive STIT necessity rule `agBoxR`. -/
def derives_agBoxR_erase {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
    (hu : u ∉ (⟨Λ.rel, Λ.ideal, insert (w, .agBox i φ) Λ.gamma⟩ : Sequent n).labels)
    (d : Derives n k ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
    Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .agBox i φ) Λ.gamma⟩ (h + 1) :=
  .agBoxR i w u φ (Finset.mem_insert_self _ _) hu
    (derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))

/-- Erasing deontic obligation rule `oughtR`. -/
def derives_oughtR_erase {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
    (hu : u ∉ (⟨Λ.rel, Λ.ideal, insert (w, .ought i φ) Λ.gamma⟩ : Sequent n).labels)
    (d : Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
    Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .ought i φ) Λ.gamma⟩ (h + 1) :=
  .oughtR i w u φ (Finset.mem_insert_self _ _) hu
    (derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))

/-! ### Height-preserving invertibility of superset rules -/

/-- Height-preserving invertibility of `diaR`. -/
def derives_diaR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w u : ℕ) (φ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .dia φ) Λ.gamma⟩ h) :
    Derives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) (insert (w, .dia φ) Λ.gamma)⟩ h :=
  derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))

/-- Height-preserving invertibility of `agDiaR`. -/
def derives_agDiaR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
    (d : Derives n k ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (w, .agDia i φ) Λ.gamma⟩ h) :
    Derives n k ⟨insert (i, w, u) Λ.rel, Λ.ideal,
      insert (u, φ) (insert (w, .agDia i φ) Λ.gamma)⟩ h :=
  derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))

/-- Height-preserving invertibility of `permR`. -/
def derives_permR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
    (d : Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal, insert (w, .perm i φ) Λ.gamma⟩ h) :
    Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal,
      insert (u, φ) (insert (w, .perm i φ) Λ.gamma)⟩ h :=
  derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))

/-- Height-preserving invertibility of `ref`. -/
def derives_ref_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w : ℕ)
    (d : Derives n k Λ h) :
    Derives n k ⟨insert (i, w, w) Λ.rel, Λ.ideal, Λ.gamma⟩ h :=
  derives_wk_hp d (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl)

/-- Height-preserving invertibility of `euc`. -/
def derives_euc_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u v : ℕ)
    (d : Derives n k ⟨insert (i, w, u) (insert (i, w, v) Λ.rel), Λ.ideal, Λ.gamma⟩ h) :
    Derives n k ⟨insert (i, u, v) (insert (i, w, u) (insert (i, w, v) Λ.rel)),
      Λ.ideal, Λ.gamma⟩ h :=
  derives_wk_hp d (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl)

/-- Height-preserving invertibility of `d2`. -/
def derives_d2_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (u : ℕ)
    (d : Derives n k Λ h) :
    Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal, Λ.gamma⟩ h :=
  derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) Finset.Subset.rfl)

/-- Height-preserving invertibility of `d3`. -/
def derives_d3_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ)
    (d : Derives n k ⟨insert (i, w, u) Λ.rel, insert (i, w) Λ.ideal, Λ.gamma⟩ h) :
    Derives n k ⟨insert (i, w, u) Λ.rel, insert (i, u) (insert (i, w) Λ.ideal), Λ.gamma⟩ h :=
  derives_wk_hp d (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) Finset.Subset.rfl)

/-- Height-preserving invertibility of `ioa`. -/
def derives_ioa_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w : Fin n → ℕ) (u : ℕ)
    (d : Derives n k Λ h) :
    Derives n k ⟨Λ.rel ∪ ioaAtoms w u, Λ.ideal, Λ.gamma⟩ h :=
  derives_wk_hp d
    (Sequent.subset_mk Finset.subset_union_left Finset.Subset.rfl Finset.Subset.rfl)

/-- Height-preserving invertibility of `apc`. -/
def derives_apc_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w : Fin (k + 1) → ℕ)
    (m j : Fin (k + 1)) (d : Derives n k Λ h) :
    Derives n k ⟨insert (i, w m, w j) Λ.rel, Λ.ideal, Λ.gamma⟩ h :=
  derives_wk_hp d (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl)

/-! ### Strong (erasing) height-preserving invertibility -/

private theorem insert_subset_insert_of_subset {α : Type*} [DecidableEq α]
    {a b : α} {s t : Finset α} (h : s ⊆ insert b t) :
    insert a s ⊆ insert b (insert a t) := by
  intro e he
  simp only [Finset.mem_insert] at he ⊢
  rcases he with rfl | he
  · exact Or.inr (Or.inl rfl)
  · have hm := h he
    simp only [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hm)

private theorem insert2_subset_insert_of_subset {α : Type*} [DecidableEq α]
    {a₁ a₂ b : α} {s t : Finset α} (h : s ⊆ insert b t) :
    insert a₁ (insert a₂ s) ⊆ insert b (insert a₁ (insert a₂ t)) := by
  intro e he
  simp only [Finset.mem_insert] at he ⊢
  rcases he with rfl | rfl | he
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · have hm := h he
    simp only [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr hm))

private theorem subst_gamma_insert_of_not_mem {n : ℕ} {Λ Λ' : Sequent n} {u v : ℕ}
    {φ : Formula n} (hv : v ∉ Λ.labels) (h : Λ'.gamma = insert (v, φ) Λ.gamma) :
    (Λ'.subst u v).gamma = insert (u, φ) Λ.gamma := by
  ext ⟨x, χ⟩
  simp only [Sequent.mem_subst_gamma_iff, h, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨w', ⟨rfl, rfl⟩ | h', rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · have hw' : w' ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, h'⟩))))
      exact Or.inr (by simpa [Sequent.substLabel_ne u v w' hw'] using h')
  · rintro (⟨rfl, rfl⟩ | h')
    · exact ⟨v, Or.inl ⟨rfl, rfl⟩, by simp⟩
    · have hx : x ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, h'⟩))))
      exact ⟨x, Or.inr h', Sequent.substLabel_ne u v x hx⟩

private theorem subst_rel_insert_of_not_mem {n : ℕ} {Λ Λ' : Sequent n} {i : Fin n}
    {w u v : ℕ} (hv : v ∉ Λ.labels) (hwv : w ≠ v) (h : Λ'.rel = insert (i, w, v) Λ.rel) :
    (Λ'.subst u v).rel = insert (i, w, u) Λ.rel := by
  ext ⟨j, x, y⟩
  simp only [Sequent.mem_subst_rel_iff, h, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨w', y', ⟨hj, hw', hy'⟩ | h', rfl, rfl⟩
    · rw [hj, hw', hy']
      exact Or.inl ⟨rfl, Sequent.substLabel_ne u v w hwv, by simp⟩
    · have hw' : w' ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, y', h'⟩))
      have hy' : y' ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, w', h'⟩)))
      exact Or.inr
        (by simpa [Sequent.substLabel_ne u v w' hw', Sequent.substLabel_ne u v y' hy'] using h')
  · rintro (⟨hj, hx, hy⟩ | h')
    · rw [hj, hx, hy]
      exact ⟨w, v, Or.inl ⟨rfl, rfl, rfl⟩, Sequent.substLabel_ne u v w hwv, by simp⟩
    · have hx : x ≠ v := fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, y, h'⟩))
      have hy : y ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, x, h'⟩)))
      exact ⟨x, y, Or.inr h', Sequent.substLabel_ne u v x hx, Sequent.substLabel_ne u v y hy⟩

private theorem subst_ideal_insert_of_not_mem {n : ℕ} {Λ Λ' : Sequent n} {i : Fin n}
    {u v : ℕ} (hv : v ∉ Λ.labels) (h : Λ'.ideal = insert (i, v) Λ.ideal) :
    (Λ'.subst u v).ideal = insert (i, u) Λ.ideal := by
  ext ⟨j, x⟩
  simp only [Sequent.mem_subst_ideal_iff, h, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨w', ⟨hj, hw'⟩ | h', rfl⟩
    · rw [hj, hw']; exact Or.inl ⟨rfl, by simp⟩
    · have hw' : w' ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, h'⟩))))
      exact Or.inr (by simpa [Sequent.substLabel_ne u v w' hw'] using h')
  · rintro (⟨hj, hx⟩ | h')
    · rw [hj, hx]; exact ⟨v, Or.inl ⟨rfl, rfl⟩, by simp⟩
    · have hx : x ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, h'⟩))))
      exact ⟨x, Or.inr h', Sequent.substLabel_ne u v x hx⟩

private theorem subst_rel_union_ioa_of_not_mem {n : ℕ} {Λ Λ' : Sequent n}
    {w : Fin n → ℕ} {u v : ℕ} (hv : v ∉ Λ.labels) (h : Λ'.rel = Λ.rel ∪ ioaAtoms w v) :
    (Λ'.subst u v).rel = Λ.rel ∪ ioaAtoms (fun i ↦ Sequent.substLabel u v (w i)) u := by
  ext ⟨j, x, y⟩
  simp only [Sequent.mem_subst_rel_iff, h, Finset.mem_union, mem_ioaAtoms_iff]
  constructor
  · rintro ⟨w', y', h' | ⟨hw', hy'⟩, rfl, rfl⟩
    · have hw' : w' ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, y', h'⟩))
      have hy' : y' ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, w', h'⟩)))
      exact Or.inl
        (by simpa [Sequent.substLabel_ne u v w' hw', Sequent.substLabel_ne u v y' hy'] using h')
    · rw [hw', hy']; exact Or.inr ⟨rfl, by simp⟩
  · rintro (h' | ⟨hx, hy⟩)
    · have hx : x ≠ v := fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, y, h'⟩))
      have hy : y ≠ v :=
        fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, x, h'⟩)))
      exact ⟨x, y, Or.inl h', Sequent.substLabel_ne u v x hx, Sequent.substLabel_ne u v y hy⟩
    · rw [hx, hy]; exact ⟨w j, v, Or.inr ⟨rfl, rfl⟩, rfl, by simp⟩

/-- Unified specification of the six strong erasing invertibility targets. -/
private inductive InvTarget (n : ℕ) : Type
  | conL (w : ℕ) (φ ψ : Formula n)
  | conR (w : ℕ) (φ ψ : Formula n)
  | dis (w : ℕ) (φ ψ : Formula n)
  | box (w u : ℕ) (φ : Formula n)
  | agBox (i : Fin n) (w u : ℕ) (φ : Formula n)
  | ought (i : Fin n) (w u : ℕ) (φ : Formula n)

private def InvTarget.principal {n : ℕ} : InvTarget n → ℕ × Formula n
  | .conL w φ ψ => (w, .and φ ψ)
  | .conR w φ ψ => (w, .and φ ψ)
  | .dis w φ ψ => (w, .or φ ψ)
  | .box w _ φ => (w, .box φ)
  | .agBox i w _ φ => (w, .agBox i φ)
  | .ought i w _ φ => (w, .ought i φ)

private def InvTarget.apply {n : ℕ} : InvTarget n → Sequent n → Sequent n
  | .conL w φ _, Λ => ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩
  | .conR w _ ψ, Λ => ⟨Λ.rel, Λ.ideal, insert (w, ψ) Λ.gamma⟩
  | .dis w φ ψ, Λ => ⟨Λ.rel, Λ.ideal, insert (w, φ) (insert (w, ψ) Λ.gamma)⟩
  | .box _ u φ, Λ => ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
  | .agBox i w u φ, Λ => ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
  | .ought i _ u φ, Λ => ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩

private theorem InvTarget.subset_apply {n : ℕ} (t : InvTarget n) (Λ : Sequent n) :
    Λ ⊆ t.apply Λ := by
  cases t
  · exact Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _)
  · exact Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _)
  · exact Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  · exact Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _)
  · exact Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl (Finset.subset_insert _ _)
  · exact Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) (Finset.subset_insert _ _)

private theorem InvTarget.apply_idem {n : ℕ} (t : InvTarget n) (Λ : Sequent n) :
    t.apply (t.apply Λ) = t.apply Λ := by
  cases t <;> simp only [InvTarget.apply, Finset.insert_idem]
  ext p
  · rfl
  · rfl
  · simp only [Finset.mem_insert]
    tauto

private theorem InvTarget.apply_insert_rel {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (e : Fin n × ℕ × ℕ) :
    t.apply ⟨insert e Λ.rel, Λ.ideal, Λ.gamma⟩ ⊆
      ⟨insert e (t.apply Λ).rel, (t.apply Λ).ideal, (t.apply Λ).gamma⟩ := by
  cases t <;> refine Sequent.subset_mk ?_ Finset.Subset.rfl Finset.Subset.rfl
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.apply_union_rel {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (S : Finset (Fin n × ℕ × ℕ)) :
    t.apply ⟨Λ.rel ∪ S, Λ.ideal, Λ.gamma⟩ ⊆
      ⟨(t.apply Λ).rel ∪ S, (t.apply Λ).ideal, (t.apply Λ).gamma⟩ := by
  cases t <;> refine Sequent.subset_mk ?_ Finset.Subset.rfl Finset.Subset.rfl
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.apply_insert_ideal {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (e : Fin n × ℕ) :
    t.apply ⟨Λ.rel, insert e Λ.ideal, Λ.gamma⟩ ⊆
      ⟨(t.apply Λ).rel, insert e (t.apply Λ).ideal, (t.apply Λ).gamma⟩ := by
  cases t <;> refine Sequent.subset_mk Finset.Subset.rfl ?_ Finset.Subset.rfl
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.apply_insert_gamma {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (e : ℕ × Formula n) :
    t.apply ⟨Λ.rel, Λ.ideal, insert e Λ.gamma⟩ ⊆
      ⟨(t.apply Λ).rel, (t.apply Λ).ideal, insert e (t.apply Λ).gamma⟩ := by
  cases t <;> refine Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl ?_
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.apply_insert2_gamma {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (e₁ e₂ : ℕ × Formula n) :
    t.apply ⟨Λ.rel, Λ.ideal, insert e₁ (insert e₂ Λ.gamma)⟩ ⊆
      ⟨(t.apply Λ).rel, (t.apply Λ).ideal, insert e₁ (insert e₂ (t.apply Λ).gamma)⟩ := by
  cases t <;> refine Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl ?_
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.apply_insert_rel_gamma {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (er : Fin n × ℕ × ℕ) (eg : ℕ × Formula n) :
    t.apply ⟨insert er Λ.rel, Λ.ideal, insert eg Λ.gamma⟩ ⊆
      ⟨insert er (t.apply Λ).rel, (t.apply Λ).ideal, insert eg (t.apply Λ).gamma⟩ := by
  cases t <;> refine Sequent.subset_mk ?_ Finset.Subset.rfl ?_
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.apply_insert_ideal_gamma {n : ℕ} (t : InvTarget n) (Λ : Sequent n)
    (ei : Fin n × ℕ) (eg : ℕ × Formula n) :
    t.apply ⟨Λ.rel, insert ei Λ.ideal, insert eg Λ.gamma⟩ ⊆
      ⟨(t.apply Λ).rel, insert ei (t.apply Λ).ideal, insert eg (t.apply Λ).gamma⟩ := by
  cases t <;> refine Sequent.subset_mk Finset.Subset.rfl ?_ ?_
  all_goals intro x hx; simp [InvTarget.apply] at hx ⊢; tauto

private theorem InvTarget.mem_of_ne {n : ℕ} {t : InvTarget n} {Λ' Λ : Sequent n}
    {e : ℕ × Formula n} (hgamma : Λ'.gamma ⊆ insert t.principal Λ.gamma)
    (he : e ∈ Λ'.gamma) (hne : e ≠ t.principal) : e ∈ (t.apply Λ).gamma := by
  have hmem := hgamma he
  rw [Finset.mem_insert] at hmem
  exact Sequent.subset_gamma (t.subset_apply Λ) (hmem.resolve_left hne)

/-- Unified height-preserving strong invertibility recursion for `conR`, `disR`, `boxR`,
`agBoxR`, and `oughtR`. -/
private def inv_aux {n k : ℕ} (t : InvTarget n) :
    ∀ (h : ℕ) (Λ' Λ : Sequent n),
      Derives n k Λ' h →
      Λ'.rel = Λ.rel →
      Λ'.ideal = Λ.ideal →
      Λ'.gamma ⊆ insert t.principal Λ.gamma →
      HpDerives n k (t.apply Λ) h
  | _, Λ', Λ, .id x p hp hn, _, _, hgamma =>
    have h1 : (x, .var p) ≠ t.principal := by cases t <;> simp [InvTarget.principal]
    have h2 : (x, .nvar p) ≠ t.principal := by cases t <;> simp [InvTarget.principal]
    ⟨0, le_rfl, .id x p (t.mem_of_ne hgamma hp h1) (t.mem_of_ne hgamma hn h2)⟩
  | _, Λ', Λ, .conR x φ' ψ' hmem d₁ d₂, hrel, hideal, hgamma =>
    if hEq : (x, Formula.and φ' ψ') = t.principal then
      match t, hEq, hgamma with
      | .conL w φ ψ, hEq, hgamma =>
        have hEq' : x = w ∧ φ' = φ ∧ ψ' = ψ := by simpa [InvTarget.principal] using hEq
        let r := inv_aux (.conL w φ ψ) _ _ (InvTarget.apply (.conL w φ ψ) Λ) d₁ hrel hideal
          (by simpa [InvTarget.apply, hEq'.1, hEq'.2.1] using
            insert_subset_insert_of_subset (a := (x, φ')) hgamma)
        ⟨r.height, r.le.trans (Nat.le_succ_of_le (le_max_left _ _)),
          r.der.castSeq (InvTarget.apply_idem (.conL w φ ψ) Λ)⟩
      | .conR w φ ψ, hEq, hgamma =>
        have hEq' : x = w ∧ φ' = φ ∧ ψ' = ψ := by simpa [InvTarget.principal] using hEq
        let r := inv_aux (.conR w φ ψ) _ _ (InvTarget.apply (.conR w φ ψ) Λ) d₂ hrel hideal
          (by simpa [InvTarget.apply, hEq'.1, hEq'.2.2] using
            insert_subset_insert_of_subset (a := (x, ψ')) hgamma)
        ⟨r.height, r.le.trans (Nat.le_succ_of_le (le_max_right _ _)),
          r.der.castSeq (InvTarget.apply_idem (.conR w φ ψ) Λ)⟩
      | .dis _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .box _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .agBox _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .ought _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
    else
      let r₁ := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (x, φ') Λ.gamma⟩ d₁ hrel hideal
        (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_gamma Λ (x, φ'))
      let r₂ := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (x, ψ') Λ.gamma⟩ d₂ hrel hideal
        (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_gamma Λ (x, ψ'))
      ⟨max r₁.height r₂.height + 1, Nat.succ_le_succ (max_le_max r₁.le r₂.le),
        .conR x φ' ψ' (t.mem_of_ne hgamma hmem hEq) r₁.der r₂.der⟩
  | _, Λ', Λ, .disR x φ' ψ' hmem d₁, hrel, hideal, hgamma =>
    if hEq : (x, Formula.or φ' ψ') = t.principal then
      match t, hEq, hgamma with
      | .dis w φ ψ, hEq, hgamma =>
        have hEq' : x = w ∧ φ' = φ ∧ ψ' = ψ := by simpa [InvTarget.principal] using hEq
        let r := inv_aux (.dis w φ ψ) _ _ (InvTarget.apply (.dis w φ ψ) Λ) d₁ hrel hideal
          (by simpa [InvTarget.apply, hEq'.1, hEq'.2.1, hEq'.2.2] using
            insert2_subset_insert_of_subset (a₁ := (x, φ')) (a₂ := (x, ψ')) hgamma)
        ⟨r.height, Nat.le_succ_of_le r.le,
          r.der.castSeq (InvTarget.apply_idem (.dis w φ ψ) Λ)⟩
      | .conL _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .conR _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .box _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .agBox _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .ought _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
    else
      let r := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (x, φ') (insert (x, ψ') Λ.gamma)⟩ d₁
        hrel hideal (insert2_subset_insert_of_subset hgamma)).wk
        (t.apply_insert2_gamma Λ (x, φ') (x, ψ'))
      ⟨r.height + 1, Nat.succ_le_succ r.le,
        .disR x φ' ψ' (t.mem_of_ne hgamma hmem hEq) r.der⟩
  | _, Λ', Λ, .boxR x v χ hmem hv d₁, hrel, hideal, hgamma =>
    if hEq : (x, Formula.box χ) = t.principal then
      match t, hEq, hgamma with
      | .box w u φ, hEq, hgamma =>
        have hEq' : x = w ∧ χ = φ := by simpa [InvTarget.principal] using hEq
        let d₁' := derives_sub_hp u v d₁
        have heq : (Sequent.mk Λ'.rel Λ'.ideal (insert (v, χ) Λ'.gamma)).subst u v =
            ⟨Λ'.rel, Λ'.ideal, insert (u, φ) Λ'.gamma⟩ := by
          ext : 1
          · exact Sequent.subst_rel_eq_of_not_mem_labels (Λ := Λ') hv rfl
          · exact Sequent.subst_ideal_eq_of_not_mem_labels (Λ := Λ') hv rfl
          · rw [subst_gamma_insert_of_not_mem (Λ := Λ') hv rfl, hEq'.2]
        let r := inv_aux (.box w u φ) _ _ (InvTarget.apply (.box w u φ) Λ) (d₁'.castSeq heq)
          hrel hideal (insert_subset_insert_of_subset hgamma)
        ⟨r.height, Nat.le_succ_of_le r.le,
          r.der.castSeq (InvTarget.apply_idem (.box w u φ) Λ)⟩
      | .conL _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .conR _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .dis _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .agBox _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .ought _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
    else
      let v' := (t.apply Λ).fresh
      let d₁' := derives_sub_hp v' v d₁
      have heq : (Sequent.mk Λ'.rel Λ'.ideal (insert (v, χ) Λ'.gamma)).subst v' v =
          ⟨Λ'.rel, Λ'.ideal, insert (v', χ) Λ'.gamma⟩ := by
        ext : 1
        · exact Sequent.subst_rel_eq_of_not_mem_labels (Λ := Λ') hv rfl
        · exact Sequent.subst_ideal_eq_of_not_mem_labels (Λ := Λ') hv rfl
        · exact subst_gamma_insert_of_not_mem (Λ := Λ') hv rfl
      let r := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (v', χ) Λ.gamma⟩ (d₁'.castSeq heq)
        hrel hideal (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_gamma Λ (v', χ))
      ⟨r.height + 1, Nat.succ_le_succ r.le,
        .boxR x v' χ (t.mem_of_ne hgamma hmem hEq) (t.apply Λ).fresh_not_mem_labels r.der⟩
  | _, Λ', Λ, .diaR x u' χ hmem d₁, hrel, hideal, hgamma =>
    have hne : (x, Formula.dia χ) ≠ t.principal := by cases t <;> simp [InvTarget.principal]
    let r := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (u', χ) Λ.gamma⟩ d₁ hrel hideal
      (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_gamma Λ (u', χ))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .diaR x u' χ (t.mem_of_ne hgamma hmem hne) r.der⟩
  | _, Λ', Λ, .agBoxR j x v χ hmem hv d₁, hrel, hideal, hgamma =>
    have hxv : x ≠ v :=
      fun heq ↦ hv (heq ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨.agBox j χ, hmem⟩))))
    if hEq : (x, Formula.agBox j χ) = t.principal then
      match t, hEq, hgamma with
      | .agBox i w u φ, hEq, hgamma =>
        have hEq' : x = w ∧ j = i ∧ χ = φ := by simpa [InvTarget.principal] using hEq
        let d₁' := derives_sub_hp u v d₁
        have heq : (Sequent.mk (insert (j, x, v) Λ'.rel) Λ'.ideal
            (insert (v, χ) Λ'.gamma)).subst u v =
            ⟨insert (i, w, u) Λ'.rel, Λ'.ideal, insert (u, φ) Λ'.gamma⟩ := by
          ext : 1
          · rw [subst_rel_insert_of_not_mem (Λ := Λ') hv hxv rfl, hEq'.1, hEq'.2.1]
          · exact Sequent.subst_ideal_eq_of_not_mem_labels (Λ := Λ') hv rfl
          · rw [subst_gamma_insert_of_not_mem (Λ := Λ') hv rfl, hEq'.2.2]
        let r := inv_aux (.agBox i w u φ) _ _ (InvTarget.apply (.agBox i w u φ) Λ)
          (d₁'.castSeq heq) (by simp [InvTarget.apply, hrel]) hideal
          (insert_subset_insert_of_subset hgamma)
        ⟨r.height, Nat.le_succ_of_le r.le,
          r.der.castSeq (InvTarget.apply_idem (.agBox i w u φ) Λ)⟩
      | .conL _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .conR _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .dis _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .box _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .ought _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
    else
      let v' := (t.apply Λ).fresh
      let d₁' := derives_sub_hp v' v d₁
      have heq : (Sequent.mk (insert (j, x, v) Λ'.rel) Λ'.ideal
          (insert (v, χ) Λ'.gamma)).subst v' v =
          ⟨insert (j, x, v') Λ'.rel, Λ'.ideal, insert (v', χ) Λ'.gamma⟩ := by
        ext : 1
        · exact subst_rel_insert_of_not_mem (Λ := Λ') hv hxv rfl
        · exact Sequent.subst_ideal_eq_of_not_mem_labels (Λ := Λ') hv rfl
        · exact subst_gamma_insert_of_not_mem (Λ := Λ') hv rfl
      let r := (inv_aux t _ _ ⟨insert (j, x, v') Λ.rel, Λ.ideal, insert (v', χ) Λ.gamma⟩
        (d₁'.castSeq heq) (by simp [hrel]) hideal
        (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_rel_gamma Λ (j, x, v') (v', χ))
      ⟨r.height + 1, Nat.succ_le_succ r.le,
        .agBoxR j x v' χ (t.mem_of_ne hgamma hmem hEq) (t.apply Λ).fresh_not_mem_labels r.der⟩
  | _, Λ', Λ, .agDiaR j x u' χ hru hmem d₁, hrel, hideal, hgamma =>
    have hne : (x, Formula.agDia j χ) ≠ t.principal := by cases t <;> simp [InvTarget.principal]
    let r := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (u', χ) Λ.gamma⟩ d₁ hrel hideal
      (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_gamma Λ (u', χ))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .agDiaR j x u' χ (Sequent.subset_rel (t.subset_apply Λ) (hrel ▸ hru))
        (t.mem_of_ne hgamma hmem hne) r.der⟩
  | _, Λ', Λ, .oughtR j x v χ hmem hv d₁, hrel, hideal, hgamma =>
    if hEq : (x, Formula.ought j χ) = t.principal then
      match t, hEq, hgamma with
      | .ought i w u φ, hEq, hgamma =>
        have hEq' : x = w ∧ j = i ∧ χ = φ := by simpa [InvTarget.principal] using hEq
        let d₁' := derives_sub_hp u v d₁
        have heq : (Sequent.mk Λ'.rel (insert (j, v) Λ'.ideal)
            (insert (v, χ) Λ'.gamma)).subst u v =
            ⟨Λ'.rel, insert (i, u) Λ'.ideal, insert (u, φ) Λ'.gamma⟩ := by
          ext : 1
          · exact Sequent.subst_rel_eq_of_not_mem_labels (Λ := Λ') hv rfl
          · rw [subst_ideal_insert_of_not_mem (Λ := Λ') hv rfl, hEq'.2.1]
          · rw [subst_gamma_insert_of_not_mem (Λ := Λ') hv rfl, hEq'.2.2]
        let r := inv_aux (.ought i w u φ) _ _ (InvTarget.apply (.ought i w u φ) Λ)
          (d₁'.castSeq heq) hrel (by simp [InvTarget.apply, hideal])
          (insert_subset_insert_of_subset hgamma)
        ⟨r.height, Nat.le_succ_of_le r.le,
          r.der.castSeq (InvTarget.apply_idem (.ought i w u φ) Λ)⟩
      | .conL _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .conR _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .dis _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .box _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
      | .agBox _ _ _ _, hEq, _ => by simp [InvTarget.principal] at hEq
    else
      let v' := (t.apply Λ).fresh
      let d₁' := derives_sub_hp v' v d₁
      have heq : (Sequent.mk Λ'.rel (insert (j, v) Λ'.ideal)
          (insert (v, χ) Λ'.gamma)).subst v' v =
          ⟨Λ'.rel, insert (j, v') Λ'.ideal, insert (v', χ) Λ'.gamma⟩ := by
        ext : 1
        · exact Sequent.subst_rel_eq_of_not_mem_labels (Λ := Λ') hv rfl
        · exact subst_ideal_insert_of_not_mem (Λ := Λ') hv rfl
        · exact subst_gamma_insert_of_not_mem (Λ := Λ') hv rfl
      let r := (inv_aux t _ _ ⟨Λ.rel, insert (j, v') Λ.ideal, insert (v', χ) Λ.gamma⟩
        (d₁'.castSeq heq) hrel (by simp [hideal])
        (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_ideal_gamma Λ (j, v') (v', χ))
      ⟨r.height + 1, Nat.succ_le_succ r.le,
        .oughtR j x v' χ (t.mem_of_ne hgamma hmem hEq) (t.apply Λ).fresh_not_mem_labels r.der⟩
  | _, Λ', Λ, .permR j x u' χ hiu hmem d₁, hrel, hideal, hgamma =>
    have hne : (x, Formula.perm j χ) ≠ t.principal := by cases t <;> simp [InvTarget.principal]
    let r := (inv_aux t _ _ ⟨Λ.rel, Λ.ideal, insert (u', χ) Λ.gamma⟩ d₁ hrel hideal
      (insert_subset_insert_of_subset hgamma)).wk (t.apply_insert_gamma Λ (u', χ))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .permR j x u' χ (Sequent.subset_ideal (t.subset_apply Λ) (hideal ▸ hiu))
        (t.mem_of_ne hgamma hmem hne) r.der⟩
  | _, Λ', Λ, .ref j x d₁, hrel, hideal, hgamma =>
    let r := (inv_aux t _ _ ⟨insert (j, x, x) Λ.rel, Λ.ideal, Λ.gamma⟩ d₁
      (by simp [hrel]) hideal hgamma).wk (t.apply_insert_rel Λ (j, x, x))
    ⟨r.height + 1, Nat.succ_le_succ r.le, .ref j x r.der⟩
  | _, Λ', Λ, .euc j x y z hxy hxz d₁, hrel, hideal, hgamma =>
    let r := (inv_aux t _ _ ⟨insert (j, y, z) Λ.rel, Λ.ideal, Λ.gamma⟩ d₁
      (by simp [hrel]) hideal hgamma).wk (t.apply_insert_rel Λ (j, y, z))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .euc j x y z (Sequent.subset_rel (t.subset_apply Λ) (hrel ▸ hxy))
        (Sequent.subset_rel (t.subset_apply Λ) (hrel ▸ hxz)) r.der⟩
  | _, Λ', Λ, .d2 j v hv d₁, hrel, hideal, hgamma =>
    let v' := (t.apply Λ).fresh
    let d₁' := derives_sub_hp v' v d₁
    have heq : (Sequent.mk Λ'.rel (insert (j, v) Λ'.ideal) Λ'.gamma).subst v' v =
        ⟨Λ'.rel, insert (j, v') Λ'.ideal, Λ'.gamma⟩ := by
      ext : 1
      · exact Sequent.subst_rel_eq_of_not_mem_labels (Λ := Λ') hv rfl
      · exact subst_ideal_insert_of_not_mem (Λ := Λ') hv rfl
      · exact Sequent.subst_gamma_eq_of_not_mem_labels (Λ := Λ') hv rfl
    let r := (inv_aux t _ _ ⟨Λ.rel, insert (j, v') Λ.ideal, Λ.gamma⟩ (d₁'.castSeq heq)
      hrel (by simp [hideal]) hgamma).wk (t.apply_insert_ideal Λ (j, v'))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .d2 j v' (t.apply Λ).fresh_not_mem_labels r.der⟩
  | _, Λ', Λ, .d3 j x y hxy hix d₁, hrel, hideal, hgamma =>
    let r := (inv_aux t _ _ ⟨Λ.rel, insert (j, y) Λ.ideal, Λ.gamma⟩ d₁
      hrel (by simp [hideal]) hgamma).wk (t.apply_insert_ideal Λ (j, y))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .d3 j x y (Sequent.subset_rel (t.subset_apply Λ) (hrel ▸ hxy))
        (Sequent.subset_ideal (t.subset_apply Λ) (hideal ▸ hix)) r.der⟩
  | _, Λ', Λ, .ioa w_fn v hv d₁, hrel, hideal, hgamma =>
    let v' := (t.apply Λ).fresh
    let w_fn' : Fin n → ℕ := fun i ↦ Sequent.substLabel v' v (w_fn i)
    let d₁' := derives_sub_hp v' v d₁
    have heq : (Sequent.mk (Λ'.rel ∪ ioaAtoms w_fn v) Λ'.ideal Λ'.gamma).subst v' v =
        ⟨Λ'.rel ∪ ioaAtoms w_fn' v', Λ'.ideal, Λ'.gamma⟩ := by
      ext : 1
      · exact subst_rel_union_ioa_of_not_mem (Λ := Λ') hv rfl
      · exact Sequent.subst_ideal_eq_of_not_mem_labels (Λ := Λ') hv rfl
      · exact Sequent.subst_gamma_eq_of_not_mem_labels (Λ := Λ') hv rfl
    let r := (inv_aux t _ _ ⟨Λ.rel ∪ ioaAtoms w_fn' v', Λ.ideal, Λ.gamma⟩ (d₁'.castSeq heq)
      (by simp [hrel]) hideal hgamma).wk (t.apply_union_rel Λ (ioaAtoms w_fn' v'))
    ⟨r.height + 1, Nat.succ_le_succ r.le,
      .ioa w_fn' v' (t.apply Λ).fresh_not_mem_labels r.der⟩
  | _, Λ', Λ, .apc hk j w_fn hs d, hrel, hideal, hgamma =>
    let rs : ∀ (m j' : Fin (k + 1)) (hmj : m < j'),
        HpDerives n k ⟨insert (j, w_fn m, w_fn j') (t.apply Λ).rel,
          (t.apply Λ).ideal, (t.apply Λ).gamma⟩ (hs m j' hmj) :=
      fun m j' hmj ↦
        (inv_aux t _ _ ⟨insert (j, w_fn m, w_fn j') Λ.rel, Λ.ideal, Λ.gamma⟩ (d m j' hmj)
          (by simp [hrel]) hideal hgamma).wk (t.apply_insert_rel Λ (j, w_fn m, w_fn j'))
    have hsup :
        (Finset.univ.sup fun p : Fin (k + 1) × Fin (k + 1) ↦
          if hp : p.1 < p.2 then (rs p.1 p.2 hp).height else 0) ≤
        (Finset.univ.sup fun p : Fin (k + 1) × Fin (k + 1) ↦
          if hp : p.1 < p.2 then hs p.1 p.2 hp else 0) := by
      refine Finset.sup_le fun p hp ↦ ?_
      have hle := Finset.le_sup
        (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ if hp : p.1 < p.2 then hs p.1 p.2 hp else 0) hp
      by_cases hlt : p.1 < p.2
      · simp only [hlt, ↓reduceDIte] at hle ⊢
        exact (rs p.1 p.2 hlt).le.trans hle
      · simp [hlt]
    ⟨(Finset.univ.sup fun p : Fin (k + 1) × Fin (k + 1) ↦
        if hp : p.1 < p.2 then (rs p.1 p.2 hp).height else 0) + 1,
      Nat.succ_le_succ hsup,
      .apc hk j w_fn (fun m j' hmj ↦ (rs m j' hmj).height)
        (fun m j' hmj ↦ (rs m j' hmj).der)⟩
termination_by h => h
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (le_max_left _ _)
    | exact Nat.lt_succ_of_le (le_max_right _ _)
    | (have hle := Finset.le_sup
        (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ if hp : p.1 < p.2 then hs p.1 p.2 hp else 0)
        (Finset.mem_univ (m, j'))
       simp only [hmj, ↓reduceDIte] at hle
       exact Nat.lt_succ_of_le hle)

/-- Strong height-preserving left invertibility of `conR`. -/
def derives_conR_inv_left_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w : ℕ) (φ ψ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .and φ ψ) Λ.gamma⟩ h) :
    HpDerives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩ h :=
  inv_aux (.conL w φ ψ) h _ Λ d rfl rfl Finset.Subset.rfl

/-- Strong height-preserving right invertibility of `conR`. -/
def derives_conR_inv_right_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w : ℕ) (φ ψ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .and φ ψ) Λ.gamma⟩ h) :
    HpDerives n k ⟨Λ.rel, Λ.ideal, insert (w, ψ) Λ.gamma⟩ h :=
  inv_aux (.conR w φ ψ) h _ Λ d rfl rfl Finset.Subset.rfl

/-- Strong height-preserving invertibility of `disR`. -/
def derives_disR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w : ℕ) (φ ψ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .or φ ψ) Λ.gamma⟩ h) :
    HpDerives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) (insert (w, ψ) Λ.gamma)⟩ h :=
  inv_aux (.dis w φ ψ) h _ Λ d rfl rfl Finset.Subset.rfl

/-- Strong height-preserving invertibility of `boxR` for any target label `u`. -/
def derives_boxR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (w u : ℕ) (φ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .box φ) Λ.gamma⟩ h) :
    HpDerives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h :=
  inv_aux (.box w u φ) h _ Λ d rfl rfl Finset.Subset.rfl

/-- Strong height-preserving invertibility of `agBoxR` for any target label `u`. -/
def derives_agBoxR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .agBox i φ) Λ.gamma⟩ h) :
    HpDerives n k ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h :=
  inv_aux (.agBox i w u φ) h _ Λ d rfl rfl Finset.Subset.rfl

/-- Strong height-preserving invertibility of `oughtR` for any target label `u`. -/
def derives_oughtR_inv_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .ought i φ) Λ.gamma⟩ h) :
    HpDerives n k ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩ h :=
  inv_aux (.ought i w u φ) h _ Λ d rfl rfl Finset.Subset.rfl

/-! ### Cut admissibility -/

private def isBoxLike {n : ℕ} : Formula n → Bool
  | .box _ => true
  | .agBox _ _ => true
  | .ought _ _ => true
  | _ => false

private theorem isBoxLike_neg_of_isBoxLike {n : ℕ} {φ : Formula n} (h : isBoxLike φ = true) :
    isBoxLike φ.neg = false := by
  cases φ <;> simp [isBoxLike] at h ⊢

private theorem not_mem_labels_of_insert_gamma {n : ℕ} {Λ : Sequent n} {e : ℕ × Formula n} {v : ℕ}
    (hv : v ∉ (⟨Λ.rel, Λ.ideal, insert e Λ.gamma⟩ : Sequent n).labels) : v ∉ Λ.labels := by
  have hsub : Λ ⊆ ⟨Λ.rel, Λ.ideal, insert e Λ.gamma⟩ :=
    Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _)
  exact fun hm ↦ hv (Sequent.labels_mono hsub hm)

/-- Cut admissibility by nested strong induction on `(cut complexity, sum of heights)`. -/
private theorem cut_aux {n k : ℕ} (c : ℕ) :
    ∀ (hsum : ℕ) (Λ : Sequent n) (w : ℕ) (φ : Formula n) {h₁ h₂ : ℕ},
      φ.complexity ≤ c →
      h₁ + h₂ ≤ hsum →
      Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩ h₁ →
      Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ.neg) Λ.gamma⟩ h₂ →
      ∃ h : ℕ, Nonempty (Derives n k Λ h) := by
  induction c using Nat.strong_induction_on with
  | ind c ihC =>
    intro hsum
    induction hsum using Nat.strong_induction_on with
    | ind hsum ihH =>
      have cutLt : ∀ {Λ' : Sequent n} {w' : ℕ} {ψ : Formula n},
          ψ.complexity < c →
          (∃ h, Nonempty (Derives n k ⟨Λ'.rel, Λ'.ideal, insert (w', ψ) Λ'.gamma⟩ h)) →
          (∃ h, Nonempty (Derives n k ⟨Λ'.rel, Λ'.ideal, insert (w', ψ.neg) Λ'.gamma⟩ h)) →
          ∃ h, Nonempty (Derives n k Λ' h) := by
        rintro Λ' w' ψ hlt ⟨a₁, ⟨p₁⟩⟩ ⟨a₂, ⟨p₂⟩⟩
        exact ihC ψ.complexity hlt (a₁ + a₂) Λ' w' ψ le_rfl le_rfl p₁ p₂
      have cutSame : ∀ {Λ' : Sequent n} {w' : ℕ} {ψ : Formula n} {a₁ a₂ : ℕ},
          ψ.complexity ≤ c → a₁ + a₂ < hsum →
          Derives n k ⟨Λ'.rel, Λ'.ideal, insert (w', ψ) Λ'.gamma⟩ a₁ →
          Derives n k ⟨Λ'.rel, Λ'.ideal, insert (w', ψ.neg) Λ'.gamma⟩ a₂ →
          ∃ h, Nonempty (Derives n k Λ' h) :=
        fun {Λ' w' ψ a₁ a₂} hψ hlt p₁ p₂ ↦ ihH (a₁ + a₂) hlt Λ' w' ψ hψ le_rfl p₁ p₂
      suffices hmain : ∀ (Λ : Sequent n) (w : ℕ) (φ : Formula n) {h₁ h₂ : ℕ},
          isBoxLike φ = false → φ.complexity ≤ c → h₁ + h₂ ≤ hsum →
          Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩ h₁ →
          Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ.neg) Λ.gamma⟩ h₂ →
          ∃ h, Nonempty (Derives n k Λ h) by
        intro Λ w φ h₁ h₂ hc hh d₁ d₂
        cases hb : isBoxLike φ
        · exact hmain Λ w φ hb hc hh d₁ d₂
        · have hh' : h₂ + h₁ ≤ hsum := by omega
          exact hmain Λ w φ.neg (isBoxLike_neg_of_isBoxLike hb)
            (by simpa using hc) hh' d₂ (by simpa using d₁)
      intro Λ w φ h₁ h₂ hnot hc hh d₁ d₂
      generalize hΛ₁ : (Sequent.mk Λ.rel Λ.ideal (insert (w, φ) Λ.gamma)) = Λ₁ at d₁
      cases d₁ with
      | id x p hp hn =>
        rw [← hΛ₁] at hp hn
        simp only [Finset.mem_insert, Prod.mk.injEq] at hp hn
        rcases hp with ⟨rfl, rfl⟩ | hp
        · rcases hn with ⟨_, hcontra⟩ | hn
          · simp at hcontra
          · exact ⟨h₂, ⟨derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset (by simpa [Formula.neg_var] using hn) Finset.Subset.rfl))⟩⟩
        · rcases hn with ⟨rfl, rfl⟩ | hn
          · exact ⟨h₂, ⟨derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset (by simpa [Formula.neg_nvar] using hp) Finset.Subset.rfl))⟩⟩
          · exact ⟨0, ⟨.id x p hp hn⟩⟩
      | @conR _ h₁a h₁b x ψ₁ ψ₂ hmem d₁a d₁b =>
        rw [← hΛ₁] at hmem d₁a d₁b
        have hlt₁ : h₁a + h₂ < hsum := by
          have : h₁a ≤ max h₁a h₁b := le_max_left _ _; omega
        have hlt₂ : h₁b + h₂ < hsum := by
          have : h₁b ≤ max h₁a h₁b := le_max_right _ _; omega
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (x, ψ₁) Λ.gamma⟩ h) :=
          cutSame hc hlt₁
            (derives_wk_hp d₁a (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        have p₂ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (x, ψ₂) Λ.gamma⟩ h) :=
          cutSame hc hlt₂
            (derives_wk_hp d₁b (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        by_cases hEq : (x, Formula.and ψ₁ ψ₂) = (w, φ)
        · rcases Prod.mk.inj hEq with ⟨rfl, hφ⟩
          subst hφ
          have r₃ := derives_disR_inv_hp x ψ₁.neg ψ₂.neg (by simpa using d₂)
          rcases p₁ with ⟨a₁, ⟨q₁⟩⟩
          let Λ' : Sequent n := ⟨Λ.rel, Λ.ideal, insert (x, ψ₂.neg) Λ.gamma⟩
          have p₄ : ∃ h, Nonempty (Derives n k Λ' h) :=
            cutLt (Λ' := Λ') (w' := x) (ψ := ψ₁) (by simp at hc; omega)
              ⟨a₁, ⟨derives_wk_hp (Λ' := ⟨Λ'.rel, Λ'.ideal, insert (x, ψ₁) Λ'.gamma⟩) q₁
                (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
                  (Finset.insert_subset_insert (x, ψ₁) (Finset.subset_insert _ _)))⟩⟩
              ⟨r₃.height, ⟨r₃.der⟩⟩
          exact cutLt (Λ' := Λ) (w' := x) (ψ := ψ₂) (by simp at hc; omega) p₂ p₄
        · rcases p₁ with ⟨a₁, ⟨q₁⟩⟩; rcases p₂ with ⟨a₂, ⟨q₂⟩⟩
          exact ⟨max a₁ a₂ + 1,
            ⟨.conR x ψ₁ ψ₂ ((Finset.mem_insert.mp hmem).resolve_left hEq) q₁ q₂⟩⟩
      | @disR _ h₁' x ψ₁ ψ₂ hmem d₁' =>
        rw [← hΛ₁] at hmem d₁'
        have p₀ : ∃ h, Nonempty (Derives n k
            ⟨Λ.rel, Λ.ideal, insert (x, ψ₁) (insert (x, ψ₂) Λ.gamma)⟩ h) :=
          cutSame hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by intro e he; simp only [Finset.mem_insert] at he ⊢; tauto)))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _
                ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))))
        by_cases hEq : (x, Formula.or ψ₁ ψ₂) = (w, φ)
        · rcases Prod.mk.inj hEq with ⟨rfl, hφ⟩
          subst hφ
          have r₁ := derives_conR_inv_left_hp x ψ₁.neg ψ₂.neg (by simpa using d₂)
          have r₂ := derives_conR_inv_right_hp x ψ₁.neg ψ₂.neg (by simpa using d₂)
          let Λ' : Sequent n := ⟨Λ.rel, Λ.ideal, insert (x, ψ₂) Λ.gamma⟩
          have p₃ : ∃ h, Nonempty (Derives n k Λ' h) :=
            cutLt (Λ' := Λ') (w' := x) (ψ := ψ₁) (by simp at hc; omega) p₀
              ⟨r₁.height, ⟨derives_wk_hp (Λ' := ⟨Λ'.rel, Λ'.ideal, insert (x, ψ₁.neg) Λ'.gamma⟩)
                r₁.der (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
                  (Finset.insert_subset_insert (x, ψ₁.neg) (Finset.subset_insert _ _)))⟩⟩
          exact cutLt (Λ' := Λ) (w' := x) (ψ := ψ₂) (by simp at hc; omega)
            p₃ ⟨r₂.height, ⟨r₂.der⟩⟩
        · rcases p₀ with ⟨a, ⟨q⟩⟩
          exact ⟨a + 1, ⟨.disR x ψ₁ ψ₂ ((Finset.mem_insert.mp hmem).resolve_left hEq) q⟩⟩
      | @boxR _ h₁' x v ψ hmem hv d₁' =>
        rw [← hΛ₁] at hmem hv d₁'
        have hne : (x, Formula.box ψ) ≠ (w, φ) := by
          intro hEq; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; simp [isBoxLike] at hnot
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (v, ψ) Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, Λ.ideal, insert (v, ψ) Λ.gamma⟩) (w' := w) (ψ := φ) hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.boxR x v ψ ((Finset.mem_insert.mp hmem).resolve_left hne)
          (not_mem_labels_of_insert_gamma hv) q⟩⟩
      | @diaR _ h₁' x u ψ hmem d₁' =>
        rw [← hΛ₁] at hmem d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩) (w' := w) (ψ := φ) hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        by_cases hEq : (x, Formula.dia ψ) = (w, φ)
        · rcases Prod.mk.inj hEq with ⟨rfl, hφ⟩
          subst hφ
          have r₂ := derives_boxR_inv_hp x u ψ.neg (by simpa using d₂)
          exact cutLt (Λ' := Λ) (w' := u) (ψ := ψ) (by simp at hc; omega) p₁
            ⟨r₂.height, ⟨r₂.der⟩⟩
        · rcases p₁ with ⟨a, ⟨q⟩⟩
          exact ⟨a + 1, ⟨.diaR x u ψ ((Finset.mem_insert.mp hmem).resolve_left hEq) q⟩⟩
      | @agBoxR _ h₁' i x v ψ hmem hv d₁' =>
        rw [← hΛ₁] at hmem hv d₁'
        have hne : (x, Formula.agBox i ψ) ≠ (w, φ) := by
          intro hEq; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; simp [isBoxLike] at hnot
        have p₁ : ∃ h, Nonempty (Derives n k
            ⟨insert (i, x, v) Λ.rel, Λ.ideal, insert (v, ψ) Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨insert (i, x, v) Λ.rel, Λ.ideal, insert (v, ψ) Λ.gamma⟩)
            (w' := w) (ψ := φ) hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.agBoxR i x v ψ ((Finset.mem_insert.mp hmem).resolve_left hne)
          (not_mem_labels_of_insert_gamma hv) q⟩⟩
      | @agDiaR _ h₁' i x u ψ hru hmem d₁' =>
        rw [← hΛ₁] at hru hmem d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩) (w' := w) (ψ := φ) hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        by_cases hEq : (x, Formula.agDia i ψ) = (w, φ)
        · rcases Prod.mk.inj hEq with ⟨rfl, hφ⟩
          subst hφ
          have r₂ := derives_agBoxR_inv_hp i x u ψ.neg (by simpa using d₂)
          have p₂ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (u, ψ.neg) Λ.gamma⟩ h) :=
            ⟨r₂.height, ⟨r₂.der.castSeq (by rw [Finset.insert_eq_of_mem hru])⟩⟩
          exact cutLt (Λ' := Λ) (w' := u) (ψ := ψ) (by simp at hc; omega) p₁ p₂
        · rcases p₁ with ⟨a, ⟨q⟩⟩
          exact ⟨a + 1, ⟨.agDiaR i x u ψ hru ((Finset.mem_insert.mp hmem).resolve_left hEq) q⟩⟩
      | @oughtR _ h₁' i x v ψ hmem hv d₁' =>
        rw [← hΛ₁] at hmem hv d₁'
        have hne : (x, Formula.ought i ψ) ≠ (w, φ) := by
          intro hEq; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; simp [isBoxLike] at hnot
        have p₁ : ∃ h, Nonempty (Derives n k
            ⟨Λ.rel, insert (i, v) Λ.ideal, insert (v, ψ) Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, insert (i, v) Λ.ideal, insert (v, ψ) Λ.gamma⟩)
            (w' := w) (ψ := φ) hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _)
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.oughtR i x v ψ ((Finset.mem_insert.mp hmem).resolve_left hne)
          (not_mem_labels_of_insert_gamma hv) q⟩⟩
      | @permR _ h₁' i x u ψ hiu hmem d₁' =>
        rw [← hΛ₁] at hiu hmem d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩) (w' := w) (ψ := φ) hc (by omega)
            (derives_wk_hp d₁' (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (by rw [Finset.insert_comm])))
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
        by_cases hEq : (x, Formula.perm i ψ) = (w, φ)
        · rcases Prod.mk.inj hEq with ⟨rfl, hφ⟩
          subst hφ
          have r₂ := derives_oughtR_inv_hp i x u ψ.neg (by simpa using d₂)
          have p₂ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, Λ.ideal, insert (u, ψ.neg) Λ.gamma⟩ h) :=
            ⟨r₂.height, ⟨r₂.der.castSeq (by rw [Finset.insert_eq_of_mem hiu])⟩⟩
          exact cutLt (Λ' := Λ) (w' := u) (ψ := ψ) (by simp at hc; omega) p₁ p₂
        · rcases p₁ with ⟨a, ⟨q⟩⟩
          exact ⟨a + 1, ⟨.permR i x u ψ hiu ((Finset.mem_insert.mp hmem).resolve_left hEq) q⟩⟩
      | @ref _ h₁' i x d₁' =>
        rw [← hΛ₁] at d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨insert (i, x, x) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨insert (i, x, x) Λ.rel, Λ.ideal, Λ.gamma⟩) (w' := w) (ψ := φ)
            hc (by omega) d₁'
            (derives_wk_hp d₂ (Sequent.subset_mk (Finset.subset_insert _ _)
              Finset.Subset.rfl Finset.Subset.rfl))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.ref i x q⟩⟩
      | @euc _ h₁' i x y z hxy hxz d₁' =>
        rw [← hΛ₁] at hxy hxz d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨insert (i, y, z) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨insert (i, y, z) Λ.rel, Λ.ideal, Λ.gamma⟩) (w' := w) (ψ := φ)
            hc (by omega) d₁'
            (derives_wk_hp d₂ (Sequent.subset_mk (Finset.subset_insert _ _)
              Finset.Subset.rfl Finset.Subset.rfl))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.euc i x y z hxy hxz q⟩⟩
      | @d2 _ h₁' i v hv d₁' =>
        rw [← hΛ₁] at hv d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, insert (i, v) Λ.ideal, Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, insert (i, v) Λ.ideal, Λ.gamma⟩) (w' := w) (ψ := φ)
            hc (by omega) d₁'
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl
              (Finset.subset_insert _ _) Finset.Subset.rfl))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.d2 i v (not_mem_labels_of_insert_gamma hv) q⟩⟩
      | @d3 _ h₁' i x y hxy hix d₁' =>
        rw [← hΛ₁] at hxy hix d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel, insert (i, y) Λ.ideal, Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel, insert (i, y) Λ.ideal, Λ.gamma⟩) (w' := w) (ψ := φ)
            hc (by omega) d₁'
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.Subset.rfl
              (Finset.subset_insert _ _) Finset.Subset.rfl))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.d3 i x y hxy hix q⟩⟩
      | @ioa _ h₁' w_fn v hv d₁' =>
        rw [← hΛ₁] at hv d₁'
        have p₁ : ∃ h, Nonempty (Derives n k ⟨Λ.rel ∪ ioaAtoms w_fn v, Λ.ideal, Λ.gamma⟩ h) :=
          cutSame (Λ' := ⟨Λ.rel ∪ ioaAtoms w_fn v, Λ.ideal, Λ.gamma⟩) (w' := w) (ψ := φ)
            hc (by omega) d₁'
            (derives_wk_hp d₂ (Sequent.subset_mk Finset.subset_union_left
              Finset.Subset.rfl Finset.Subset.rfl))
        rcases p₁ with ⟨a, ⟨q⟩⟩
        exact ⟨a + 1, ⟨.ioa w_fn v (not_mem_labels_of_insert_gamma hv) q⟩⟩
      | @apc _ hk i w_fn hs d =>
        rw [← hΛ₁] at d
        have hbr : ∀ (m j : Fin (k + 1)) (hmj : m < j),
            ∃ h, Nonempty (Derives n k ⟨insert (i, w_fn m, w_fn j) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :=
          by
          intro m j hmj
          have hle := Finset.le_sup
            (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ if hp : p.1 < p.2 then hs p.1 p.2 hp else 0)
            (Finset.mem_univ (m, j))
          simp only [hmj, ↓reduceDIte] at hle
          exact cutSame (Λ' := ⟨insert (i, w_fn m, w_fn j) Λ.rel, Λ.ideal, Λ.gamma⟩)
            (w' := w) (ψ := φ) hc (by omega) (d m j hmj)
            (derives_wk_hp d₂ (Sequent.subset_mk (Finset.subset_insert _ _)
              Finset.Subset.rfl Finset.Subset.rfl))
        let hs' : ∀ m j : Fin (k + 1), m < j → ℕ := fun m j hmj ↦ (hbr m j hmj).choose
        let d' : ∀ m j : Fin (k + 1), (hmj : m < j) →
            Derives n k ⟨insert (i, w_fn m, w_fn j) Λ.rel, Λ.ideal, Λ.gamma⟩ (hs' m j hmj) :=
          fun m j hmj ↦ Classical.choice (hbr m j hmj).choose_spec
        exact ⟨_, ⟨.apc hk i w_fn hs' d'⟩⟩

/-- `thm:gtdsnk-properties` item 4 (`calculi.tex:306`): admissibility of `Cut` in `G3DS_n^k`. -/
theorem cut_admissible {n k : ℕ} {Λ : Sequent n} {w : ℕ} {φ : Formula n}
    (h₁ : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩)
    (h₂ : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, φ.neg) Λ.gamma⟩) :
    Provable n k Λ := by
  rcases (provable_iff n k _).mp h₁ with ⟨a₁, ⟨d₁⟩⟩
  rcases (provable_iff n k _).mp h₂ with ⟨a₂, ⟨d₂⟩⟩
  exact (provable_iff n k Λ).mpr
    (cut_aux φ.complexity (a₁ + a₂) Λ w φ le_rfl le_rfl d₁ d₂)

/-- Convenience wrapper for `cut_admissible` taking arbitrary sequents with `insert` removed via
weakening or matching. -/
theorem provable_cut {n k : ℕ} {Λ : Sequent n} {w : ℕ} {φ : Formula n}
    (h₁ : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩)
    (h₂ : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, φ.neg) Λ.gamma⟩) :
    Provable n k Λ :=
  cut_admissible h₁ h₂

end

end Papers.arxiv_2402_03148
