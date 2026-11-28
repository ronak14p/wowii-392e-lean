-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
open Finset SimpleGraph
namespace BranchDomination
variable {V : Type*} [Fintype V] [DecidableEq V]
def Twice (G : SimpleGraph V) (D : Finset V) (x : V) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ G.Adj x a ∧ G.Adj x b
def TwoDom (G : SimpleGraph V) (D : Finset V) := ∀ x ∉ D, Twice G D x
noncomputable def gamma2 (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, TwoDom G D ∧ D.card = k}
def HasMatching (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop :=
  ∃ f : (Fin k × Bool) ↪ V, ∀ i, f (i,false) ∈ U ∧ f (i,true) ∈ U ∧ G.Adj (f (i,false)) (f (i,true))
noncomputable def matching (G : SimpleGraph V) (U : Finset V) : ℕ := by
  classical
  exact (range (Fintype.card V + 1)).sup fun k => if HasMatching G U k then k else 0
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def minima := univ.filter fun v => ∀ w, G.degree v ≤ G.degree w
def twos := univ.filter fun v => G.degree v = 2
def nb (U : Finset V) := U.biUnion (fun v => G.neighborFinset v)
def singles := univ.filter fun v => ((G.neighborFinset v) ∩ nb G (minima G)).card = 1
noncomputable def budget := matching G univ + matching G (nb G (twos G))
def Conjecture392e : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W]
  (H : SimpleGraph W) [DecidableRel H.Adj], 2 < Fintype.card W → H.Connected →
  gamma2 H ≤ budget H + (minima H).card
def Conjecture392f : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W]
  (H : SimpleGraph W) [DecidableRel H.Adj], 2 < Fintype.card W → H.Connected →
  gamma2 H ≤ budget H + (singles H).card

abbrev Slot := Fin 9
abbrev Vertex := (Fin 7 × Slot) ⊕ Fin 4
def arm (i : Fin 7) (x : Slot) : Vertex := .inl (i,x)
def core (x : Fin 4) : Vertex := .inr x
def row (x : Slot) : Finset Slot :=
  #[{4,5}, {5,6,8}, {6,7,8}, {6,7,8}, {0,7}, {0,1}, {1,2,3}, {2,3,4}, {1,2,3}][x.val]!
def spine (a b : Fin 4) : Prop := (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)
def relation : Vertex → Vertex → Prop
  | .inl (i,x), .inl (j,y) => i = j ∧ y ∈ row x
  | .inl (_,x), .inr b | .inr b, .inl (_,x) => x = 0 ∧ b = 0
  | .inr a, .inr b => spine a b
instance (v w : Vertex) : Decidable (relation v w) := by
  rcases v with ⟨i,x⟩|a <;> rcases w with ⟨j,y⟩|b <;> simp only [relation,spine] <;> infer_instance
def graph : SimpleGraph Vertex where
  Adj := relation
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (relation x y))

def height : Vertex → ℕ
  | .inl (_,x) => #[1,3,4,4,2,2,4,3,4][x.val]!
  | .inr a => if a = 0 then 0 else if a = 1 then 1 else 2
private theorem connected : graph.Connected := by
  have descend : ∀ x, x ≠ core 0 → ∃ y, graph.Adj x y ∧ height y < height x := by decide +kernel
  have path (x : Vertex) : graph.Reachable x (core 0) := by
    induction x using (measure height).wf.induction with
    | h x ih =>
      by_cases eq : x = core 0
      · subst x; exact .refl _
      obtain ⟨y,hy,lt⟩ := descend x eq
      exact hy.reachable.trans (ih y lt)
  exact {preconnected := fun x y => (path x).trans (path y).symm, nonempty := ⟨core 0⟩}

def localCondition (B : Finset Slot) := ∀ x : Slot, x ≠ 0 → x ∉ B → 2 ≤ (row x ∩ B).card
instance (B : Finset Slot) : Decidable (localCondition B) := by unfold localCondition; infer_instance
private theorem local_count : ∀ B : Finset Slot, localCondition B → 5 ≤ B.card := by decide +kernel
def selected (D : Finset Vertex) (i : Fin 7) := univ.filter fun x => arm i x ∈ D

private theorem neighbor_local (i : Fin 7) (x : Slot) (hx : x ≠ 0) (y : Vertex)
    (h : graph.Adj (arm i x) y) : ∃ z ∈ row x, y = arm i z := by
  rcases y with ⟨j,z⟩|a
  · change i = j ∧ z ∈ row x at h
    obtain ⟨rfl,hz⟩ := h
    exact ⟨z,hz,rfl⟩
  · exact False.elim (hx h.1)

private theorem count_block (D : Finset Vertex) (dom : TwoDom graph D) (i : Fin 7) :
    5 ≤ (selected D i).card := by
  apply local_count
  intro x hx hout
  have out : arm i x ∉ D := fun h => hout (by simp [selected,h])
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := dom _ out
  obtain ⟨u,hu,rfl⟩ := neighbor_local i x hx a ea
  obtain ⟨v,hv,rfl⟩ := neighbor_local i x hx b eb
  exact one_lt_card.mpr ⟨u,mem_inter.mpr ⟨hu,by simpa [selected] using ha⟩,
    v,mem_inter.mpr ⟨hv,by simpa [selected] using hb⟩,fun e => ne (congrArg (arm i) e)⟩

private theorem leaf_in (D : Finset Vertex) (dom : TwoDom graph D) (v : Fin 4) (hv : v = 2 ∨ v = 3) :
    core v ∈ D := by
  by_contra out
  obtain ⟨a,_,b,_,ne,ea,eb⟩ := dom _ out
  have onlyNeighbor : ∀ (w : Fin 4), w = 2 ∨ w = 3 → ∀ x, graph.Adj (core w) x → x = core 1 := by decide +kernel
  exact ne ((onlyNeighbor v hv a ea).trans (onlyNeighbor v hv b eb).symm)

private theorem lower : 37 ≤ gamma2 graph := by
  apply le_csInf (s := {n | ∃ D : Finset Vertex, TwoDom graph D ∧ D.card = n})
  · exact ⟨_,univ,(fun v out => False.elim (out (mem_univ v))),rfl⟩
  rintro _ ⟨D,dom,rfl⟩
  let w (x : Vertex) : ℕ := if x ∈ D then 1 else 0
  have all : D.card = ∑ x : Vertex, w x := by simp [w]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at all
  have blocks : ∑ _ : Fin 7, 5 ≤ ∑ i : Fin 7, ∑ x : Slot, w (arm i x) := by
    apply sum_le_sum
    intro i _
    simpa [selected,w] using count_block D dom i
  have end1 := leaf_in D dom 2 (Or.inl rfl)
  have end2 := leaf_in D dom 3 (Or.inr rfl)
  have tailSum : 2 ≤ ∑ x : Fin 4, w (core x) := by
    have enumerated : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
    rw [enumerated]
    simp (disch := decide) only [sum_insert,sum_singleton]
    have h2 : w (core 2) = 1 := by simp [w,end1]
    have h3 : w (core 3) = 1 := by simp [w,end2]
    omega
  change D.card = (∑ i : Fin 7, ∑ x : Slot, w (arm i x)) + ∑ x : Fin 4, w (core x) at all
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at blocks
  omega

def degreeValue : Vertex → ℕ
  | .inl (_,x) => if x = 4 ∨ x = 5 then 2 else 3
  | .inr a => if a = 0 then 8 else if a = 1 then 3 else 1
private theorem degrees : ∀ x, graph.degree x = degreeValue x := by decide +kernel
private theorem min_eq : minima graph = {core 2,core 3} := by
  unfold minima
  simp only [degrees]
  decide +kernel
private theorem singles_count : (singles graph).card = 3 := by
  unfold singles
  rw [min_eq]
  decide +kernel
def marked : Vertex → Bool
  | .inl (_,x) => x == 0 || x == 1 || x == 7
  | .inr _ => false
def special : Finset Vertex := univ.filter fun v => marked v
private theorem neighbors_eq : nb graph (twos graph) = special := by
  unfold twos
  simp only [degrees]
  decide +kernel
private theorem no_internal : ∀ x ∈ special, ∀ y ∈ special, ¬ graph.Adj x y := by decide +kernel
private theorem matching_bound (U : Finset Vertex) : matching graph U ≤ 33 := by
  classical
  apply Finset.sup_le
  intro k _
  split
  next h =>
    obtain ⟨f,_⟩ := h
    have card := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_sum,Vertex,Slot] at card
    omega
  next => omega
private theorem no_matching : matching graph special = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro k _
  split
  next h =>
    by_contra! positive
    obtain ⟨f,hf⟩ := h
    obtain ⟨a,b,adj⟩ := hf ⟨0,positive⟩
    exact no_internal _ a _ b adj
  next => omega
private theorem budget_bound : budget graph ≤ 33 := by
  unfold budget
  rw [neighbors_eq,no_matching,Nat.add_zero]
  exact matching_bound _
theorem not_conjecture392e : ¬ Conjecture392e := by
  intro h
  have proposed := h Vertex graph (by decide) connected
  have count : (minima graph).card = 2 := by rw [min_eq]; decide
  have := lower
  have := budget_bound
  omega
theorem not_conjecture392f : ¬ Conjecture392f := by
  intro h
  have proposed := h Vertex graph (by decide) connected
  have := lower
  have := budget_bound
  have := singles_count
  omega
end BranchDomination
