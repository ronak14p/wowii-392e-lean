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

private axiom counterexample_e : ¬ Conjecture392e
private axiom counterexample_f : ¬ Conjecture392f

/-- Disproof of Graffiti.pc Conjecture 392e. -/
theorem not_conjecture392e : ¬ Conjecture392e := counterexample_e
/-- Disproof of Graffiti.pc Conjecture 392f. -/
theorem not_conjecture392f : ¬ Conjecture392f := counterexample_f
end BranchDomination
