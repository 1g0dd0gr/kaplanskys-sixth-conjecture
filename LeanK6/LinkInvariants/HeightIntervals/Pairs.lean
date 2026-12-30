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

public import LeanK6.LinkInvariants.HeightIntervals.Glide
public import LeanK6.LinkInvariants.HeightIntervals.Corners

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

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable {p q : MeshState C n}

def swapMesh (i : Vertex C n) (p : MeshState C n) : MeshState C n :=
  (compose (glide (cycle C n) i (xCoord p.1) (yCoord p.1))
    (exchange (cycle C n) i (yCoord p.1))
    (glide (cycle C n) i (zCoord p.1) (yCoord p.1)), p.2)

theorem swapMesh_cont (hn : 3 ≤ n) (u : ∀ j, j ≠ i → yCoord p.1 j ≠ yCoord p.1 (cycle C n j)) :
    ContinuousAt (swapMesh i) p := by
  have g := coord_tendsto (tendsto_id (x:=𝓝 p)) 1
  have s := cycle_noShort C hn
  exact (tendsto_compose
    (tends_glide s u (coord_tendsto tendsto_id 0) g)
    (tends_exchange _ _ g)
    (tends_glide s u (coord_tendsto tendsto_id 2) g)).prodMk_nhds (continuous_snd.tendsto _)

theorem swapMesh_twice (hn : 3 ≤ n) (r : Function.Injective (yCoord p.1)) (i : Vertex C n) :
    swapMesh i (swapMesh i p) = p := by
  let σ := cycle C n
  let y := yCoord p.1
  change (compose (glide σ i (glide σ i (xCoord p.1) y) (exchange σ i y))
    (exchange σ i (exchange σ i y))
    (glide σ i (glide σ i (zCoord p.1) y) (exchange σ i y)),p.2) = p
  rw [glide_twice (cycle_noShort C hn) r,glide_twice (cycle_noShort C hn) r,exchange_twice]
  dsimp [y]
  rw [compose_self]

theorem swapMesh_fixed (hn : 3 ≤ n) (t : SingleTie (yCoord p.1) i (cycle C n i)) :
    swapMesh i p = p := by
  rw [swapMesh,glide_fixed (cycle_noShort C hn) t,glide_fixed (cycle_noShort C hn) t,
    exchange_fixed t.2.1,compose_self]

theorem switch_above (p : MeshState C n) (i : Vertex C n) : above (swapMesh i p) i = - above p i := by
  change exchange (cycle C n) i (yCoord p.1) (cycle C n i) - exchange (cycle C n) i (yCoord p.1) i = _
  rw [exchange_start,exchange_end,above,neg_sub]

variable [Finite C]

theorem pair_near (hn : 3 ≤ n) (t : SingleTie (yCoord p.1) i (cycle C n i))
    {P : MeshState C n → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q, P q ∧ P (swapMesh i q) ∧ xyRegular q.1 ∧ xyRegular (swapMesh i q).1 ∧ 0 < above q i := by
  have s := cycle_noShort C hn
  have u := (swapMesh_cont hn (fun _ => t.ne s)).tendsto
  rw [swapMesh_fixed hn t] at u
  obtain ⟨r,⟨a,b⟩,reg⟩ := regular_near (h.eventually_nhds.and (u.eventually h.eventually_nhds))
  have y : Function.Injective (yCoord (swapMesh i r).1) := injective_exchange _ _ reg.inj
  have w := (swapMesh_cont (i:=i) (p:=swapMesh i r) hn (fun j _ => y.ne (s.step j))).tendsto
  rw [swapMesh_twice hn reg.inj] at w
  have z : ∀ᶠ q in 𝓝 (swapMesh i r), xyRegular (swapMesh i q).1 :=
    eventually_regular (coord_tendsto w 0) (coord_tendsto w 1) reg
  obtain ⟨q,⟨⟨d,e⟩,f⟩,g⟩ := regular_near ((b.and (w.eventually a)).and z)
  rcases lt_or_gt_of_ne (regular_tilted g hn i) with k|k
  · refine ⟨swapMesh i q,e,?_,f,?_,?_⟩
    · rwa [swapMesh_twice hn g.inj]
    · rwa [swapMesh_twice hn g.inj]
    rwa [switch_above,neg_pos]
  exact ⟨q,d,e,g,f,k⟩

theorem at_lane (a : Admissible p) (l : ClearLane (cycle C n) (xCoord p.1) (yCoord p.1) i)
    (col : C → D)
    (h : ∀ᶠ q in 𝓝 p, ∀ (r : xyRegular q.1) (r' : xyRegular (swapMesh i q).1), 0 < above q i →
      countTurns q.1 q.2 = countTurns (swapMesh i q).1 (swapMesh i q).2 →
      read q r a.count col = read (swapMesh i q) r' a.count col) : Determined p col := by
  apply one_change a i (single_flat l.tie a.count)
  intro S m
  obtain ⟨q,⟨⟨f,g⟩,j⟩,⟨⟨u,v⟩,_⟩,r,r',pos⟩ := pair_near a.count l.tie
    (((eventually_mem_set.mpr m).and (stable_turns a l.projected)).and h)
  exact ⟨_,u,q,f,r',r,by rwa [switch_above,neg_lt_zero],pos,(j r r' pos (g.trans v.symm)).symm⟩

end LeanK6.Divisibility.Slabs
end

