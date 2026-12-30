"""Main-layer witness parameters. The auxiliary and L2 trials are shared."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Profile:
    name: str
    marks: tuple[int, int]
    leaves: tuple[int, int]
    trials: tuple[int, int]
    groups: tuple[int, int]

    @property
    def protocols(self):
        return (334 + self.trials[0], 124 + self.trials[1])


COARSE = Profile("coarse", (67200, 5880), (180, 121), (323, 269), (5827, 5866))
WIDE = Profile("wide", (70000, 6100), (172, 117), (274, 209), (3593, 3333))
RECOVERED = Profile("recovered", (69000, 6000), (177, 119), (292, 233), (4127, 4038))

REFIT = Profile("refit", RECOVERED.marks, (109, 87), (193, 170), (2789, 3049))


def profile(wide):
    """Preserve the coarse and wide generators' boolean interface."""
    if isinstance(wide, Profile):
        return wide
    return WIDE if wide else COARSE
