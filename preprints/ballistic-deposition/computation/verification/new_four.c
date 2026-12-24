#define main run_two
#include "four_levels.c"
#undef main
int main(void) {
    verify(lower(4,26,114,193,280,6)==23326996046LL);
    return 0;
}
