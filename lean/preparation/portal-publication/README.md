# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which layers of quantum measurement classicality are open or closed?

## Original statement

    For each positive finite dimension $d$ and each choice of nonempty finite outcome sets $X$ and $Y$, let $\mathcal O_X^d \times \mathcal O_Y^d$ be the space of pairs of POVMs on $\mathbb C^d$ with those respective outcome sets. Equip it with the relative topology from entrywise convergence of the effect matrices. Determine which of the broadcastable, one-side broadcastable, mutually nondisturbing, and nondisturbing layers are open and which are closed in this space.
    
    The Lean target asks for a proof that all four layers are closed for every such choice of parameters and that their openness is classified as follows. Write $m=|X|$ and $n=|Y|$.
    
    - The broadcastable layer is open exactly when $d=1$, or $m=1$ and $n\le 2$, or $n=1$ and $m\le 2$.
    - Each of the other three layers is open exactly when $d=1$, $m=1$, or $n=1$.

## Source or original work

    Arindam Mitra. Layers of classicality in the compatibility of measurements. Physical Review A 104, 022206 (2021). Section Four, Conclusion, page nine, right column, second item. Section Two, pages two and three, defines the layers.

## Definitions and assumptions

    A POVM is a family of positive semidefinite effects that sum to the identity $I$. A state $\rho$ is a positive semidefinite matrix with $\operatorname{Tr}\rho=1$. Quantum channels are completely positive trace-preserving maps. The layers include every pair satisfying the corresponding condition.
    
    - A pair $(A,B)$ is broadcastable if a single channel $\Lambda$ from the input to two copies of that system satisfies, for every state $\rho$ and every effect $E$ of either POVM,
      $$\operatorname{Tr}(\rho E)=\operatorname{Tr}[\Lambda(\rho)(E\otimes I)]=\operatorname{Tr}[\Lambda(\rho)(I\otimes E)].$$
    - The pair is one-side broadcastable if one such channel satisfies $\operatorname{Tr}(\rho A_x)=\operatorname{Tr}[\Lambda(\rho)(A_x\otimes I)]$ and $\operatorname{Tr}(\rho B_y)=\operatorname{Tr}[\Lambda(\rho)(I\otimes B_y)]$ for every $\rho$, $x\in X$, and $y\in Y$.
    - Measuring $A$ without disturbing $B$ means that there is an instrument $(\mathcal I_x)_{x\in X}$ from the system to itself. Its maps are completely positive and their sum $\mathcal I_{\rm tot}=\sum_{x\in X}\mathcal I_x$ is trace-preserving. It satisfies $\operatorname{Tr}[\mathcal I_x(\rho)]=\operatorname{Tr}(\rho A_x)$ and $\operatorname{Tr}[\mathcal I_{\rm tot}(\rho) B_y]=\operatorname{Tr}(\rho B_y)$ for every $\rho$, $x\in X$, and $y\in Y$. The reverse direction exchanges $A$ and $B$. Mutual nondisturbance requires instruments for both directions. Nondisturbance requires an instrument for at least one direction.
