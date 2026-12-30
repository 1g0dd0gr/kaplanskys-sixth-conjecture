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

public import LeanK6.Moduli.MarkedSpheres.Parents

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r]

def Records {C : Tree m} (g : Twisted m r) (w : C.Weights r) : Prop :=
  turns m r g = C.install r w

theorem Records.vertex {C : Tree m} {g : Twisted m r} {w : C.Weights r} (h : Records g w)
    {S : Cluster m} {i j : Fin m} (f : C.Fork S i j) :
    phase r i j g = w.1 ⟨S,f.vertex⟩ := by
  change (turns m r g).val i j = _
  rw [h,Tree.install_edge w f]

theorem Records.frame {C : Tree m} {g : Twisted m r} {w : C.Weights r} (h : Records g w)
    (i : Fin m) : phase r i i g = w.2 i := by
  change (turns m r g).val i i = _
  rw [h,Tree.install_frame]

def readWeights {p : Labelled m r} {C : Tree m} (e : project p.proj = C.coord)
    (g : MulAction.stabilizer (Twisted m r) p) : C.Weights r :=
  (Tree.atLabel e).symm g

theorem records_read {p : Labelled m r} {C : Tree m} (e : project p.proj = C.coord)
    (g : MulAction.stabilizer (Twisted m r) p) : Records g.val (readWeights e g) := by
  have h := Tree.atLabel_turns e (readWeights e g)
  rw [readWeights,MulEquiv.apply_symm_apply] at h
  exact h

abbrev Automorphisms (p : Labelled m r) := ↥(MulAction.stabilizer (Twisted m r) p)

variable {t s n a : ℕ} {J : Join t s n a} {C : Tree t} {D : Tree s} {G : Tree n}

def glueAutomorphisms (J : Join t s n a) (p : Labelled t r) (q : Labelled s r) :
    Automorphisms p × Automorphisms q →* Automorphisms (J.glue p q) where
  toFun u := ⟨joinMotion J u.1.val u.2.val,by
    rw [MulAction.mem_stabilizer_iff,joinMotion,← J.glue_act,
      MulAction.mem_stabilizer_iff.mp u.1.property,MulAction.mem_stabilizer_iff.mp u.2.property]⟩
  map_one' := Subtype.ext (map_one (clutchHom r J.sum J.mark J.one))
  map_mul' u v := Subtype.ext (map_mul (clutchHom r J.sum J.mark J.one)
    (u.1.val,u.2.val) (v.1.val,v.2.val))

structure Restriction (h : Grafted J C D G) (u : C.Weights r) (v : D.Weights r)
    (w : G.Weights r) : Prop where
  outside : ∀ U, w.1 (h.outside U) = u.1 U
  inside : ∀ V, w.1 (h.inside V) = (u.2 ⟨a,J.mark⟩)⁻¹ * v.1 V
  old : ∀ i, i ∉ run n a s → w.2 i = u.2 (J.out i)
  new : ∀ i, i ∈ run n a s → w.2 i = u.2 ⟨a,J.mark⟩ * v.2 (J.into i)

theorem restriction (h : Grafted J C D G) {u : C.Weights r} {v : D.Weights r}
    {w : G.Weights r} {g : Twisted t r} {k : Twisted s r}
    (hg : Records g u) (hk : Records k v) (hj : Records (joinMotion J g k) w) :
    Restriction h u v w := by
  constructor
  · intro U
    obtain ⟨i,j,ne,f,f'⟩ := h.outer_fork U
    exact (hj.vertex f').symm.trans ((outside_edge J ne g k).trans (hg.vertex f))
  · intro V
    obtain ⟨i,j,hi,hj',f,f'⟩ := h.inner_fork V
    refine (hj.vertex f').symm.trans ?_
    rw [inside_edge J f'.ne hi hj' g k,hg.frame,hk.vertex f]
  · intro i hi
    exact (hj.frame i).symm.trans
      ((outside_edge J (fun b => hi b.1) g k).trans (hg.frame (J.out i)))
  intro i hi
  rw [← hj.frame,inside_frame J hi,hg.frame,hk.frame]

end LeanK6.Divisibility.Moduli
end
