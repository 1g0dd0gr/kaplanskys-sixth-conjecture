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

public import LeanK6.LinkInvariants.HeightIntervals.Paste

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

variable {I : Type*} {l₀ : Filter I} {F G J F' G' J' : I → V → ℝ} [Finite V]

theorem neighborhood (hy : Heights σ y)
    (f : Tendsto F l₀ (𝓝 x)) (g : Tendsto G l₀ (𝓝 y)) (j : Tendsto J l₀ (𝓝 z)) (h : ℝ) :
    ∃ m n : ℝ, h ∈ Ioo m n ∧
      (∀ᶠ w in l₀, ∀ t ∈ Ioo m n, Controls σ x y z h (F w) (G w) (J w) t) := by
  have e := eventually_controls (l:=l₀ ×ˢ 𝓝 h) hy (f.comp tendsto_fst)
    (g.comp tendsto_fst) (j.comp tendsto_fst) tendsto_snd
  obtain ⟨p,hp,q,hq,he⟩ := Filter.eventually_prod_iff.mp e
  obtain ⟨m,n,mh,mn⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  exact ⟨m,n,mh,hp.mono fun _ hw _ ht => he hw (mn ht)⟩

theorem local_control (hy : Heights σ y)
    (f : Tendsto F l₀ (𝓝 x)) (g : Tendsto G l₀ (𝓝 y)) (j : Tendsto J l₀ (𝓝 z)) (h : ℝ) :
    ∀ᶠ w in l₀, ∀ᶠ t in 𝓝 h, Controls σ x y z h (F w) (G w) (J w) t := by
  obtain ⟨m,n,mh,p⟩ := neighborhood hy f g j h
  exact p.mono fun _ hw => (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mh)).mono hw

def Related (σ : Equiv.Perm V) (x y z : V → ℝ) (color : V → C)
    (l₀ : Filter I) (F G J F' G' J' : I → V → ℝ) (a b : ℝ) : Prop :=
  ∀ᶠ w in l₀, Regular (F w) (G w) → Regular (F' w) (G' w) →
    up σ (G w) = up σ y → up σ (G' w) = up σ y → ∀ {es fs K L A},
    Trace σ (F w) (G w) (J w) es → Trace σ (F' w) (G' w) (J' w) fs →
    (∀ v, Balance σ y K L A (shift σ y z (F w) (G w) (F' w) (G' w)) v) →
    Reach σ x y z (F w) (G w) (J w) (F' w) (G' w) (J' w) color K L A es fs a b

theorem connect (ctr : Centered σ x y z)
    (f : Tendsto F l₀ (𝓝 x)) (g : Tendsto G l₀ (𝓝 y)) (j : Tendsto J l₀ (𝓝 z))
    (f' : Tendsto F' l₀ (𝓝 x)) (g' : Tendsto G' l₀ (𝓝 y)) (j' : Tendsto J' l₀ (𝓝 z))
    (color : V → C) (ab : a < b) (fa : Free y a) (fb : Free y b) :
    Related σ x y z color l₀ F G J F' G' J' a b := by
  refine connect_free (y:=y) ?_ ?_ ab fa fb
  · intro a b c e u _ rb _ h k
    filter_upwards [h,k,local_control ctr.height f g j b,
      local_control ctr.height f' g' j' b] with w h k p q r r' o o' es fs K L A T T' H
    exact Reach.paste ctr r r' T T' e u rb (h r r' o o' T T' H) (k r r' o o' T T' H) p q
  intro h
  obtain ⟨d,e,dh,p⟩ := neighborhood ctr.height f g j h
  obtain ⟨d',e',dh',q⟩ := neighborhood ctr.height f' g' j' h
  have cc : ∀ᶠ t in 𝓝 h, Controls σ x y z h x y z t :=
    eventually_controls ctr.height tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_id
  obtain ⟨U,hU,ou,mh⟩ := mem_nhds_iff.mp cc
  let W := (Ioo d e ∩ Ioo d' e') ∩ U
  have op : IsOpen W := (isOpen_Ioo.inter isOpen_Ioo).inter ou
  refine ⟨W,op,⟨⟨dh,dh'⟩,mh⟩,?_⟩
  intro a ha b hb _ _ _
  filter_upwards [p,q] with w pw qw r r' o o' es fs K L A T T' H
  refine ⟨W,op.mem_nhds ha,W,op.mem_nhds hb,?_⟩
  intro t ht u hu s v s' v' a₀ b₀ a₁ b₁ p q f g P Q V₀ V₁
  have within : ∀ i, i ∈ Icc t u → i ∈ Ioo d e ∩ Ioo d' e' := fun i hi =>
    ⟨⟨ht.1.1.1.trans_le hi.1,hi.2.trans_lt hu.1.1.2⟩,
      ⟨ht.1.2.1.trans_le hi.1,hi.2.trans_lt hu.1.2.2⟩⟩
  exact local_square ⟨ctr,r,T,fun i hi => pw _ (within i hi).1⟩
    ⟨ctr,r',T',fun i hi => qw _ (within i hi).2⟩
    a₀ b₀ a₁ b₁ (hU ha.2) (hU hb.2) o o' H P Q V₀ V₁

end LeanK6.Divisibility.Slabs
end

