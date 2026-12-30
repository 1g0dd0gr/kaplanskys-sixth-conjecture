/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Moduli.NormalizedBoundary.Components
public import LeanK6.Moduli.RootStacks.Equations.TransportSheaf
public import LeanK6.Moduli.RootStacks.Equations.Sieve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Normalization.Components
open CategoryTheory Algebraic.Fibered
open scoped Classical

variable {ι : Type} [Fintype ι] {S T U : Site}

def pull (e : Components ι S.unop) (f : T ⟶ S) : Components ι T.unop :=
  e.map f.unop.hom.toRingHom

theorem pull_val (e : Components ι S.unop) (f : T ⟶ S) (i : ι) :
    (e.pull f).val i = f.unop.hom (e.val i) := rfl

theorem pull_id (e : Components ι S.unop) : e.pull (𝟙 S) = e := rfl

theorem pull_comp (e : Components ι S.unop) (f : T ⟶ S) (g : U ⟶ T) :
    (e.pull f).pull g = e.pull (g ≫ f) := rfl

theorem pull_oneAt (i : ι) (f : T ⟶ S) :
    (oneAt S.unop i).pull f = oneAt T.unop i := map_oneAt _ _

def constant (e : Components ι S.unop) : Sieve S where
  arrows := fun {T} f => ∃ i, e.pull f = oneAt T.unop i
  downward_closed := by
    rintro T U f ⟨i,hi⟩ g
    exact ⟨i,(congrArg (pull · g) hi).trans (pull_oneAt i g)⟩

theorem covering (e : Components ι S.unop) : e.constant ∈ etaleTopology S := by
  apply covers_etale
  intro p hp
  obtain ⟨i,hi⟩ : ∃ i, e.val i ∉ p := by
    by_contra! h
    exact hp.one_notMem (e.total ▸ p.sum_mem (fun i _ => h i))
  obtain ⟨B,_,_,f,hf,he,q,hq,k⟩ := Gather.basic_open _ p hp hi
  exact ⟨Opposite.op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom f).op,
    ⟨i,(e.map f.toRingHom).oneAt_of_unit hf⟩,he,q,hq,k⟩

variable {P : Sieve S} (h : P ∈ etaleTopology S)
include h

theorem unique (e d : Components ι S.unop)
    (a : ∀ {T : Site} (f : T ⟶ S), P f → e.pull f = d.pull f) : e = d :=
  ext fun i => Frame.Transport.unique_scalar h _ _ fun f hf =>
    congrArg (fun c => c.val i) (a f hf)

theorem glue (p : ∀ {T : Site} (f : T ⟶ S), P f → Components ι T.unop)
    (a : ∀ {T U : Site} (f : T ⟶ S) (hf : P f) (g : U ⟶ T),
      (p f hf).pull g = p (g ≫ f) (P.downward_closed hf g)) :
    ∃! e : Components ι S.unop, ∀ {T : Site} (f : T ⟶ S) (hf : P f), e.pull f = p f hf := by
  choose v hv using fun i => Frame.Transport.glue_scalar h
    (fun f hf => (p f hf).val i) (fun f hf g => congrArg (fun d => d.val i) (a f hf g))
  have b (i : ι) : v i * v i = v i :=
    Frame.Transport.unique_scalar h _ _ fun f hf => by rw [map_mul,hv i f hf,(p f hf).idem]
  have c (i j : ι) (k : i ≠ j) : v i * v j = 0 :=
    Frame.Transport.unique_scalar h _ _ fun f hf => by
      rw [map_mul,hv i f hf,hv j f hf,(p f hf).orthogonal _ _ k,map_zero]
  have t : ∑ i, v i = 1 := Frame.Transport.unique_scalar h _ _ fun f hf => by
    rw [map_sum,map_one,← (p f hf).total]
    exact Finset.sum_congr rfl fun i _ => hv i f hf
  let e : Components ι S.unop := ⟨v,b,c,t⟩
  have he {T : Site} (f : T ⟶ S) (hf : P f) : e.pull f = p f hf := ext fun i => hv i f hf
  exact ⟨e,he,fun d hd => unique h d e fun f hf => (hd f hf).trans (he f hf).symm⟩

end LeanK6.Divisibility.RootAlgebra.Normalization.Components
end
