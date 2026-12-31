import TheoremT
import TheoremD
import TheoremG4
import TheoremC
import TheoremE
import TheoremL

/-!
# The trap theorem joined with the four-player theorems

`solvable_relabel`: solvability does not depend on the names of the players.
`joined`: a constant-sum game with a pair `{d,e}`, `c = v {d,e}`, is solvable when `c` satisfies
the trap condition of Theorem T and the reduced game on the other players is solvable.
`Four w`: `w` satisfies the hypothesis of Theorem D, G4, C (with its existence condition), E or L.
`joined_four`: the corollary for six players.
-/

open Finset

namespace VNM.Joining

/-! ## Relabelling the players -/

section
variable {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  (e : M ≃ N) (v : Finset N → ℝ)

/-- The game `v` on the players `M`. -/
def relabel : Finset M → ℝ := fun S => v (S.map e.toEmbedding)

lemma imp_relabel (x : M → ℝ) :
    x ∈ imputations (relabel e v) ↔ (fun i => x (e.symm i)) ∈ imputations v := by
  unfold imputations relabel
  simp only [Set.mem_setOf_eq, map_univ_equiv, map_singleton, Equiv.coe_toEmbedding]
  rw [Equiv.sum_comp e.symm x]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · have := h (e.symm i)
    rwa [Equiv.apply_symm_apply] at this
  · have := h (e i)
    rwa [Equiv.symm_apply_apply] at this

theorem solvable_relabel (h : Solvable (relabel e v)) : Solvable v := by
  obtain ⟨K, hK⟩ := h
  have back : ∀ y : N → ℝ, (fun i => (fun j => y (e j)) (e.symm i)) = y := fun y => by
    funext i; simp
  refine ⟨{y | (fun i => y (e i)) ∈ K}, isStable_of (fun y hy => ?_) (fun x hx y hy d => ?_)
    (fun y hy out => ?_)⟩
  · have := (imp_relabel e v _).1 (hK.1 hy)
    rwa [back] at this
  · obtain ⟨S, ne, le, lt⟩ := d
    refine hK.internal hx hy ⟨S.map e.symm.toEmbedding, ne.map, ?_, fun i hi => ?_⟩
    · have s : ∑ i ∈ S.map e.symm.toEmbedding, x (e i) = ∑ i ∈ S, x i := by
        rw [sum_map]; exact sum_congr rfl fun i _ => by simp
      have m : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
        ext i; simp
      unfold relabel
      rw [m, s]; exact le
    · rw [mem_map_equiv, Equiv.symm_symm] at hi
      exact lt _ hi
  · have yI : (fun i => y (e i)) ∈ imputations (relabel e v) :=
      (imp_relabel e v _).2 (by rwa [back])
    obtain ⟨x, xK, S, ne, le, lt⟩ := hK.external yI out
    refine ⟨fun i => x (e.symm i), ?_, S.map e.toEmbedding, ne.map, ?_, fun i hi => ?_⟩
    · show (fun i => x (e.symm (e i))) ∈ K
      simpa only [Equiv.symm_apply_apply] using xK
    · have s : ∑ i ∈ S.map e.toEmbedding, x (e.symm i) = ∑ i ∈ S, x i := by
        rw [sum_map]; exact sum_congr rfl fun i _ => by simp
      rw [s]; exact le
    · rw [mem_map_equiv] at hi
      have := lt _ hi
      simpa only [Equiv.apply_symm_apply] using this

end

/-! ## The four-player theorems -/

variable {M : Type*} [Fintype M] [DecidableEq M] (w : Finset M → ℝ)

/-- The hypotheses of the four-player theorems D, G4, C, E and L. -/
def Four : Prop :=
  VNM.FourD.Hyp w ∨ (∃ a J, VNM.FourG.Hyp w a J) ∨
  (∃ p, VNM.Four.Hyp w p ∧ (VNM.Four.m w p = 0 ∨ ¬ ∃ z, VNM.Four.Bad w p z)) ∨
  (∃ e : Fin 4 ≃ M, VNM.TheoremE.Hyp (relabel e w)) ∨
  (∃ c s, VNM.TheoremL.Hyp w c s)

theorem four_solvable (h4 : Fintype.card M = 4) (h : Four w) : Solvable w := by
  have e4 : Fin 4 ≃ M := (Fintype.equivFinOfCardEq h4).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : M → M, ∀ k, σ k ≠ k := by
    refine ⟨fun k => e4 (e4.symm k + 1), fun k hk => ?_⟩
    have h1 : e4.symm k + 1 = e4.symm k := by
      have := congrArg e4.symm hk
      rwa [Equiv.symm_apply_apply] at this
    have : ∀ a : Fin 4, a + 1 ≠ a := by decide
    exact this _ h1
  rcases h with h | ⟨a, J, h⟩ | ⟨p, h, c⟩ | ⟨e, h⟩ | ⟨c, s, h⟩
  · exact ⟨_, VNM.FourD.theoremD h4 h σ hσ⟩
  · exact ⟨_, VNM.FourG.theoremG4 h4 h σ hσ⟩
  · exact ⟨_, (VNM.Four.theoremC h4 h).2 c⟩
  · exact solvable_relabel e w ⟨_, VNM.TheoremE.theoremE h⟩
  · exact VNM.TheoremL.solvable h4 h

/-! ## The joining corollary -/

open VNM.Product VNM.TheoremT

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N) (d e : N)

/-- The payment: `c = v {d,e}` to `d`, nothing to `e`. -/
noncomputable def pay : N → ℝ := fun i => if i = d then v {d, e} else 0

/-- The trap condition of Theorem T at `c = v {d,e}`. -/
def Trap : Prop :=
  ∀ z : T → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = v univ →
    ∃ x ∈ imputations (sub v T (pay v d e)), B v T d (v {d, e}) (pay v d e) z x ∧
      ∀ x' ∈ imputations (sub v T (pay v d e)),
        Dominates (sub v T (pay v d e)) x' x → B v T d (v {d, e}) (pay v d e) z x'

theorem joined (h0 : ∀ i, v {i} = 0) (sa : Superadditive v) (cs : ConstantSum v)
    (hT : T.Nonempty) (de : d ≠ e) (hTc : Tᶜ = {d, e}) (trap : Trap v T d e)
    (red : Solvable (sub v T (pay v d e))) : Solvable v := by
  obtain ⟨W, hW⟩ := red
  have split : v T + v {d, e} = v univ := by rw [← hTc]; exact cs T
  have c0 : 0 ≤ v {d, e} := by
    have := sa {d} {e} (by simpa using de)
    rwa [h0, h0, add_zero, ← insert_eq] at this
  have pos : ∀ S : Finset N, 0 ≤ v S := by
    intro S
    have empty : v ∅ = 0 := by
      have := cs ∅
      rw [compl_empty] at this
      linarith
    induction S using Finset.induction with
    | empty => exact empty.ge
    | insert a S ha ih =>
      have := sa {a} S (by simpa using ha)
      rw [h0, ← insert_eq] at this
      linarith
  have hM : v (univ.erase e) = v univ := by
    have c : (univ.erase e)ᶜ = {e} := by rw [compl_erase, compl_univ, insert_empty_eq]
    have := cs (univ.erase e)
    rw [c, h0, add_zero] at this
    exact this
  refine ⟨_, theoremT v T h0 sa (pos _) hT d e de hTc hM (v {d, e}) c0
    (by linarith [pos T]) (pay v d e) rfl (Or.inl (by linarith)) trap W hW⟩

/-- **Six players**: the trap condition and a reduced game covered by D, G4, C or E. -/
theorem joined_four (six : Fintype.card N = 6) (h0 : ∀ i, v {i} = 0) (sa : Superadditive v)
    (cs : ConstantSum v) (de : d ≠ e) (hTc : Tᶜ = {d, e}) (trap : Trap v T d e)
    (red : Four (sub v T (pay v d e))) : Solvable v := by
  have c4 : T.card = 4 := by
    have h1 := card_compl T
    rw [hTc, card_pair de, six] at h1
    have := card_le_univ T
    omega
  exact joined v T d e h0 sa cs (card_pos.1 (by omega)) de hTc trap
    (four_solvable _ (by rw [Fintype.card_coe]; exact c4) red)

end VNM.Joining

#print axioms VNM.Joining.solvable_relabel
#print axioms VNM.Joining.joined
#print axioms VNM.Joining.joined_four
