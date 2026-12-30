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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleEdges

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Bundled
variable {m r : ℕ}

variable [Fact (2 ≤ m)] [NeZero r] {x y : Local m r S}

theorem realizeTagged (a : (Bundle.arrows m r).Pt S.unop)
    (s : (Bundle.source m r).app a = embed x) (t : (Bundle.target m r).app a = embed y)
    (i j : TreeIndex m) (b : (Bundle.Pair r (i,j)).Pt S.unop)
    (e : (Bundle.arrowIn r i j).app b = a) : ∃ p : x ⟶ y, send p = a := by
  rcases subsingleton_or_nontrivial S.unop with h|h
  · exact ⟨zero_change (A:=roots m r) x y,zero_affine (S:=S) _ _⟩
  obtain ⟨u,v,p,hp⟩ := realizeEdge (S:=S) i j b
  have hu : u = x := embed_injective ((start p).symm.trans (by rw [hp,e,s]))
  have hv : v = y := embed_injective ((stop p).symm.trans (by rw [hp,e,t]))
  subst u v
  exact ⟨p,hp.trans e⟩

theorem realize (a : (Bundle.arrows m r).Pt S.unop)
    (s : (Bundle.source m r).app a = embed x) (t : (Bundle.target m r).app a = embed y) :
    ∃ p : x ⟶ y, send p = a := by
  let R : Sieve S := Gather.sieve (Bundle.Pair r) a
  have hR : R ∈ etaleTopology S := Gather.covering _ _
  have loc : ∀ {T : Site} (f : T ⟶ S), R f → ∃ p : x.pull f ⟶ y.pull f,
      send p = Affine.push f.unop.hom a := by
    rintro T f ⟨⟨i,j⟩,b,e⟩
    refine realizeTagged _ ?_ ?_ i j b e
    · rw [embed_pull,← Regular.push_app,s]
    rw [embed_pull,← Regular.push_app,t]
  let w : (roots m r).Compatible R x y :=
    { app := fun f h => (loc f h).choose
      res := fun f h g => send_injective (by
        rw [send_pull,(loc f h).choose_spec,(loc (g ≫ f) (R.downward_closed h g)).choose_spec]
        rfl) }
  obtain ⟨p,hp⟩ := Atlas.Prestack.glue (A:=roots m r) hR w
  refine ⟨p,unique_affine hR _ _ ?_⟩
  intro T f hf
  rw [← send_pull,hp f hf]
  exact (loc f hf).choose_spec

def jump (e : embed x = embed y) : x ⟶ y := by
  by_cases h : Nontrivial S.unop
  · exact eqToHom (embed_injective e)
  have : Subsingleton S.unop := not_nontrivial_iff_subsingleton.mp h
  exact zero_change (A:=roots m r) x y

@[simp] theorem jump_id (x : Local m r S) : jump (x:=x) (y:=x) rfl = 𝟙 _ := by
  rcases subsingleton_or_nontrivial S.unop with h|h
  · exact zero_unique (A:=roots m r) _ _
  simp [jump,h]

theorem chain_jump (e : embed x = embed y) (f : T ⟶ S) {z : Local m r T}
    (u : embed (y.pull f) = embed z) (v : embed (x.pull f) = embed z) :
    (roots m r).map f (jump e) ≫ jump u = jump v := by
  rcases subsingleton_or_nontrivial T.unop with h|h
  · exact zero_unique (A:=roots m r) _ _
  have : Nontrivial S.unop := f.unop.hom.toRingHom.domain_nontrivial
  obtain rfl := embed_injective e
  rw [jump_id,Atlas.map_id,Category.id_comp]

theorem jump_commutes {u v : Local m r S} (e : embed x = embed u)
    (d : embed y = embed v) (p : x ⟶ y) (q : u ⟶ v) :
    p ≫ jump d = jump e ≫ q ↔ send p = send q := by
  rcases subsingleton_or_nontrivial S.unop with h|h
  · exact iff_of_true (zero_unique (A:=roots m r) _ _) (zero_affine (S:=S) _ _)
  obtain rfl := embed_injective e
  obtain rfl := embed_injective d
  rw [jump_id,jump_id,Category.comp_id,Category.id_comp]
  exact send_injective.eq_iff.symm

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
